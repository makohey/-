"""簡単さの解剖（所長発案「逆方向探索」）。

簡単に解ける問題（2-SAT・Horn-SAT・XOR-SAT・マッチング）の解き方を、外せる部品に分けて一つのエンジンにまとめた。
どの部品も多項式時間で動く。後戻り（バックトラック）は一切しない。
だから、このエンジンが「未決」と言った所が、「簡単さの部品だけでは届かない所」になる。

部品（on に入れた文字だけ使う）
  U  単位伝播（試しに値を置いたあと、決まる値を広げる）
  F  失敗リテラル：x を置いて矛盾したら ¬x が強制される → その値で式を縮める（式の意味は変わらない）
  A  自給自足の確定（autarky、オーターキー）：x を置いて伝播した結果が「触った節を全部満たす」なら、
     その割り当てを確定して、満たした節を消す（解があるかどうかは変わらない）
  B  両方ダメなら解なし：今の式で x も ¬x も伝播で矛盾 → 解なし
     （今の式は、強制値と自給自足の確定しかしていないので、元の式と「解があるかどうか」が同じ。だから健全）
  D  既定値で一気に：残りの式を「全部偽」または「全部真」で満たせるなら解あり（Horn の最小モデルの考え方）
  R  符号の付け替え：変数の符号を付け替えると Horn になるかを 2-SAT で調べ、なれば D を付け替えた座標で使う
  X  偶奇：残りの式から偶奇式を拾って掃き出し、0=1 なら解なし。矛盾がなければ掃き出しの解を試す（XOR-SAT の考え方）
  G  推測で置く（解あり専用）：A・F・B で進まなくなったら、矛盾しない方の値を自給自足でなくても置いて進む。
     ここから先は「解なし」とは言わない（推測した後の矛盾は未決）。解ありは最後に元の全節で確かめる
  M  数え上げ（マッチング）：「少なくとも1つ」の節（全部正、変数が互いに重ならない）を鳩、
     「2つ同時は禁止」の節でできる組（どの2つも同時に真になれない変数の集まり）を巣とみなし、
     鳩と巣の最大マッチングが鳩の数に足りなければ解なし（ホールの定理の考え方）
返り値は methods と同じ  ("SAT", 解) / ("UNSAT", 根拠) / ("未決", 理由)
"""
import itertools
from .core import satisfies
from .methods import read_parities, gf2, peel

ALL = frozenset("UFABDRXMG")
PART_NAMES = {"U": "単位伝播", "F": "失敗リテラル（強制値で縮める）", "A": "自給自足の確定（autarky）",
              "B": "両方ダメなら解なし", "D": "既定値（全部偽／全部真）で一気に", "R": "符号の付け替えで Horn にする",
              "X": "偶奇を拾って掃き出し", "M": "数え上げ（鳩と巣のマッチング）", "G": "推測で置く（解あり専用・後戻りなし）"}


def propagate(F, assign, cost, use_U=True):
    """F（節のリスト、各節は frozenset）に assign を置いて伝播。矛盾なら None"""
    val = dict(assign); changed = True
    while changed:
        changed = False
        for c in F:
            cost.tick("伝播", len(c))
            un = None; nun = 0; sat = False
            for l in c:
                v = val.get(abs(l))
                if v is None: nun += 1; un = l
                elif v == (l > 0): sat = True; break
            if sat: continue
            if nun == 0: return None
            if nun == 1 and use_U: val[abs(un)] = un > 0; changed = True
    return val


def simplify(F, val):
    """val を置いて、満たされた節を消し、偽のリテラルを除く"""
    out = []
    for c in F:
        if any(val.get(abs(l)) == (l > 0) for l in c if abs(l) in val): continue
        out.append(frozenset(l for l in c if abs(l) not in val))
    return out


def is_autarky(F, val, base):
    """base から増えた変数に触れた節が、全部 val で満たされているか"""
    new = set(val) - set(base)
    for c in F:
        if any(abs(l) in new for l in c) and not any(val.get(abs(l)) == (l > 0) for l in c):
            return False
    return True


def horn_flip(F, cost):
    """符号を付け替えて Horn（各節の正リテラルが1個以下）にできるか。2-SAT で解く。
    f_v＝「v を反転する」。リテラル a が付け替え後に正 ⇔ P(a)：a>0 なら ¬f_v、a<0 なら f_v。
    各節の各2リテラル a,b について (¬P(a) ∨ ¬P(b))。解があれば flip[v] を返す。なければ None。"""
    vs = sorted({abs(l) for c in F for l in c})
    P = lambda a: -abs(a) if a > 0 else abs(a)
    idx = {}
    for v in vs:
        idx[v] = len(idx); idx[-v] = len(idx)
    adj = [[] for _ in idx]
    for c in F:
        for a, b in itertools.combinations(c, 2):
            cost.tick("付け替え")
            x, y = -P(a), -P(b)                 # 節 (x ∨ y)
            adj[idx[-x]].append(idx[y]); adj[idx[-y]].append(idx[x])
    comp = scc(adj)
    flip = {}
    for v in vs:
        if comp[idx[v]] == comp[idx[-v]]: return None
        flip[v] = comp[idx[v]] < comp[idx[-v]]
    return flip


def matching_unsat(F, cost):
    """M の部品。鳩（全部正の節で、変数が他の鳩と重ならないもの）と、巣（どの2つも負の2節で禁止された変数の集まり）を作り、
    最大マッチング < 鳩の数 なら True（解なし）。巣は「2つ同時は禁止」グラフを貪欲にクリークへ分ける。"""
    conflict = {}
    for c in F:
        if len(c) == 2 and all(l < 0 for l in c):
            a, b = [-l for l in c]; conflict.setdefault(a, set()).add(b); conflict.setdefault(b, set()).add(a)
    for longest_first in (True, False):
        pigeons = []; used = set()
        for c in sorted(F, key=len, reverse=longest_first):
            if len(c) >= 2 and all(l > 0 for l in c) and not (set(c) & used):
                pigeons.append(sorted(c)); used |= set(c)
        if len(pigeons) >= 2 and _hall(pigeons, used, conflict, cost): return True
    return False


def _hall(pigeons, used, conflict, cost):
    hole = {}; holes = []
    for v in sorted(used):
        cost.tick("数え上げ")
        for h, members in enumerate(holes):
            if all(u in conflict.get(v, ()) for u in members):
                members.append(v); hole[v] = h; break
        else:
            hole[v] = len(holes); holes.append([v])
    if len(holes) >= len(pigeons): return False
    match = {}
    def aug(i, seen):
        for v in pigeons[i]:
            h = hole[v]; cost.tick("数え上げ")
            if h in seen: continue
            seen.add(h)
            if h not in match or aug(match[h], seen): match[h] = i; return True
        return False
    size = sum(1 for i in range(len(pigeons)) if aug(i, set()))
    return size < len(pigeons)


def scc(adj):
    n = len(adj); index = [-1] * n; low = [0] * n; on = [False] * n; st = []; comp = [-1] * n; c = 0; t = 0
    for s in range(n):
        if index[s] != -1: continue
        work = [(s, 0)]
        while work:
            v, i = work.pop()
            if i == 0:
                index[v] = low[v] = t; t += 1; st.append(v); on[v] = True
            rec = False
            for j in range(i, len(adj[v])):
                w = adj[v][j]
                if index[w] == -1:
                    work.append((v, j + 1)); work.append((w, 0)); rec = True; break
                elif on[w]: low[v] = min(low[v], index[w])
            if rec: continue
            if low[v] == index[v]:
                while True:
                    w = st.pop(); on[w] = False; comp[w] = c
                    if w == v: break
                c += 1
            if work:
                u = work[-1][0]; low[u] = min(low[u], low[v])
    return comp


def _rank(eqs):
    rows = []
    for vs, r in eqs:
        m = 0
        for v in vs: m |= 1 << v
        for p in rows:
            if m ^ p < m: m ^= p
        if m: rows.append(m); rows.sort(reverse=True)
    return len(rows)


def engine(on=ALL, order="false-first", trace=None):
    """trace に dict を渡すと、動き方を変えずに部品ごとの記録を残す（干渉の診断用）。
    trace["shared"] に共有変数の集合を入れておくと、共有変数がからむかどうかも数える。"""
    on = set(on)

    def T(key, k=1):
        if trace is not None: trace[key] = trace.get(key, 0) + k

    def run(F0, n, cost):
        shared = trace.get("shared", set()) if trace is not None else set()
        F = [frozenset(c) for c in F0]
        fixed = {}; guessed = [False]
        def UNSAT(why):
            return ("未決", "推測で置いた後に矛盾（" + why + "）") if guessed[0] else ("UNSAT", why)
        def finish(extra):
            sol = tuple(1 if (fixed[v] if v in fixed else extra.get(v, False)) else 0 for v in range(1, n + 1))
            return sol if satisfies(F0, sol) else None
        progress = True
        while progress:
            progress = False
            if any(len(c) == 0 for c in F): return UNSAT("空節")
            if not F:
                sol = finish({})
                return ("SAT", sol) if sol else ("未決", "作った解が元の式を満たさない")
            if "D" in on:
                for d in (False, True):
                    cost.tick("既定値", len(F))
                    if all(any((l > 0) == d for l in c) for c in F):
                        sol = finish({v: d for v in range(1, n + 1)})
                        if sol: return "SAT", sol
            if "R" in on:
                T("呼出:R")
                fl = horn_flip(F, cost)
                T("R:付け替え不可" if fl is None else "R:付け替え可")
                if fl is not None:
                    G = [frozenset(-l if fl.get(abs(l)) else l for l in c) for c in F]
                    val = propagate(G, {}, cost)
                    if val is None: return UNSAT("符号を付け替えた Horn 式が単位伝播で矛盾")
                    sol = finish({v: (not val.get(v, False)) if fl[v] else val.get(v, False) for v in fl})
                    if sol: return "SAT", sol
            if "X" in on:
                T("呼出:X")
                G = peel(F, cost)
                if frozenset() in G: return UNSAT("戻す操作（解消法）で空節")
                eqs = read_parities(G, cost)
                if trace is not None and eqs:
                    trace["X:行数"] = len(eqs); trace["X:階数"] = _rank(eqs)
                if eqs:
                    st, x = gf2(eqs, n, cost)
                    if st == "矛盾": T("X:矛盾"); return UNSAT("残りの式の偶奇が 0=1")
                    sol = finish({v: bool(x[v - 1]) for v in range(1, n + 1)})
                    if sol: return "SAT", sol
                    if trace is not None:
                        cand = tuple(1 if (fixed[v] if v in fixed else x[v - 1]) else 0 for v in range(1, n + 1))
                        bad = [c for c in F0 if not any((cand[abs(l) - 1] == 1) == (l > 0) for l in c)]
                        T("X:候補が満たさない節", len(bad)); T("X:そのうち共有変数を含む節", sum(1 for c in bad if any(abs(l) in shared for l in c)))
            if "M" in on and matching_unsat(F, cost):
                return UNSAT("鳩と巣の最大マッチングが鳩の数に足りない")
            tries = (False, True) if order == "false-first" else (True, False)
            for x in sorted({abs(l) for c in F for l in c}):
                if not any(abs(l) == x for c in F for l in c): continue
                res = {b: propagate(F, {x: b}, cost, use_U="U" in on) for b in tries}
                if "A" in on:
                    T("呼出:A")
                    b = next((b for b in tries if res[b] is not None and is_autarky(F, res[b], {})), None)
                    if b is None and trace is not None:
                        for bb in tries:
                            if res[bb] is None: continue
                            T("A:確定拒否")
                            new = set(res[bb])
                            hurt = [c for c in F if any(abs(l) in new for l in c) and not any(res[bb].get(abs(l)) == (l > 0) for l in c)]
                            if any(any(abs(l) in shared for l in c) for c in hurt): T("A:拒否の残り節に共有変数")
                    if b is not None:
                        T("A:確定"); T("A:消した節", sum(1 for c in F if any(res[b].get(abs(l)) == (l > 0) for l in c if abs(l) in res[b])))
                        fixed.update(res[b]); F = simplify(F, res[b]); progress = True
                        if any(len(c) == 0 for c in F): return UNSAT("空節")
                        continue
                if res[False] is None and res[True] is None and "B" in on:
                    return UNSAT(f"x{x} も ¬x{x} も伝播で矛盾")
                if "F" in on:
                    b = next((b for b in tries if res[b] is None and res[not b] is not None), None)
                    if b is not None:
                        T("F:強制した変数")
                        fixed[x] = not b; F = simplify(F, {x: not b}); progress = True
                        if any(len(c) == 0 for c in F): return UNSAT("空節")
            if not progress and "G" in on and F:
                for x in sorted({abs(l) for c in F for l in c}):
                    b = next((b for b in tries if propagate(F, {x: b}, cost) is not None), None)
                    if b is None: return UNSAT(f"x{x} も ¬x{x} も伝播で矛盾")
                    val = propagate(F, {x: b}, cost)
                    fixed.update(val); F = simplify(F, val); guessed[0] = True; progress = True
                    break
        return "未決", f"残り {len(F)} 節・{len({abs(l) for c in F for l in c})} 変数で部品が止まった"
    run.__name__ = "簡単さエンジン[" + "".join(sorted(on)) + "]"
    return run


def backdoor(k, on=ALL):
    """簡単さの回復：残りの式でよく出る変数 k 個だけ、2^k 通り全部試し、それぞれをエンジン（後戻りなし）に渡す。
    どれか1つが解あり → 解あり（元の式で確認）。全部が解なし → 解なし。それ以外 → 未決。費用は 2^k 倍になる。"""
    inner = engine(on)
    def run(F0, n, cost):
        r = inner(F0, n, cost)
        if k == 0 or r[0] != "未決": return r
        cnt = {}
        for c in F0:
            for l in c: cnt[abs(l)] = cnt.get(abs(l), 0) + 1
        top = sorted(cnt, key=lambda v: -cnt[v])[:k]
        all_unsat = True
        for bits in itertools.product((0, 1), repeat=len(top)):
            F = [frozenset(c) for c in F0] + [frozenset({v if b else -v}) for v, b in zip(top, bits)]
            r = inner(F, n, cost)
            if r[0] == "SAT" and satisfies(F0, r[1]): return r
            if r[0] != "UNSAT": all_unsat = False
        return ("UNSAT", f"よく出る {k} 変数の 2^{k} 通りすべてで解なし") if all_unsat else ("未決", f"{k} 変数を決めても止まった")
    run.__name__ = f"簡単さエンジン＋{k}変数の全通り"
    return run
