"""差し込める「案」の置き場。

どの案も  method(F, n, cost) -> (判定, 根拠)  の形にそろえる。
  判定：  "SAT" / "UNSAT" / "未決"
  根拠：  SAT なら解（1..n の 0/1 tuple）。UNSAT なら根拠の種類を書いた文字列。未決なら理由。
費用は cost.tick("分類", 回数) で数える。分類名は自由（候補探し・確認・判定・検証 など）。
"""
import random, sys
try:
    from pysat.solvers import Solver   # 無くても構造の席は動く（丸テーブルの部品なし版）
except ImportError:
    Solver = None
from .core import unit_propagate, satisfies

sys.setrecursionlimit(100000)


# ---------- 対照：普通のSATソルバー ----------
def solver(name="minisat22", conflict_budget=None):
    """conflict_budget を決めると、その衝突回数で打ち切って「未決」にする"""
    def run(F, n, cost):
        with Solver(name=name, bootstrap_with=[sorted(c) for c in F]) as s:
            if conflict_budget:
                s.conf_budget(conflict_budget); r = s.solve_limited()
            else:
                r = s.solve()
            st = s.accum_stats()
            for k in ("conflicts", "decisions", "propagations"):
                cost.tick({"conflicts": "衝突", "decisions": "決定", "propagations": "伝播"}[k], st.get(k, 0))
            if r is None:
                return "未決", f"衝突 {conflict_budget:,} 回で打ち切り"
            if r:
                m = set(s.get_model())
                return "SAT", tuple(1 if v in m else 0 for v in range(1, n + 1))
            return "UNSAT", f"{name} の判定（外部ソルバー）"
    run.__name__ = name
    return run


# ---------- ジェンガ用：部品A〜Jでできた解き手（m13 のまま移植） ----------
PARTS = {"A": "単位伝播", "B": "純リテラル除去", "C": "衝突から節を学ぶ", "D": "再始動",
         "E": "よく出る変数から選ぶ", "F": "短い節の変数を優先", "G": "出現数で値の向きを決める",
         "H": "包含で節を減らす前処理", "I": "根で失敗リテラルを調べる", "J": "同点を無作為に崩す"}


class Budget(Exception):
    pass


def dpll(on=frozenset(PARTS), budget=3000, seed=0):
    on = set(on)

    def run(F, n, cost):
        rng = random.Random(seed)
        clauses = [tuple(sorted(set(c), key=abs)) for c in F]
        if "H" in on:
            S = sorted(set(map(frozenset, clauses)), key=len); kept = []
            for c in S:
                cost.tick("前処理", len(kept))
                if not any(k <= c for k in kept): kept.append(c)
            clauses = [tuple(c) for c in kept]
        learned = []

        def simplify(cls, assign):
            out = []
            for c in cls:
                sat = False; rest = []
                for l in c:
                    v = assign.get(abs(l))
                    if v is None: rest.append(l)
                    elif v == (l > 0): sat = True; break
                if sat: continue
                if not rest: return None
                out.append(rest)
            cost.tick("伝播", len(cls))
            return out

        def propagate(assign):
            while True:
                cls = simplify(clauses + learned, assign)
                if cls is None: return None
                if "A" in on:
                    units = [c[0] for c in cls if len(c) == 1]
                    if units:
                        for l in units:
                            if assign.get(abs(l), l > 0) != (l > 0): return None
                            assign[abs(l)] = l > 0
                        continue
                if "B" in on:
                    lits = {l for c in cls for l in c}; pure = [l for l in lits if -l not in lits]
                    if pure:
                        for l in pure: assign[abs(l)] = l > 0
                        continue
                return cls

        def choose(cls, assign):
            free = [v for v in range(1, n + 1) if v not in assign]
            if not free: return None
            if "E" in on or "F" in on:
                cnt = {}; minlen = min(len(c) for c in cls) if cls else 0
                for c in cls:
                    if "F" in on and len(c) != minlen: continue
                    for l in c: cnt[abs(l)] = cnt.get(abs(l), 0) + 1
                cand = [v for v in free if v in cnt] or free
                best = max(cnt.get(v, 0) for v in cand)
                cand = [v for v in cand if cnt.get(v, 0) == best]
            else:
                cand = [free[0]]
            v = rng.choice(cand) if "J" in on else cand[0]
            if "G" in on:
                p = sum(1 for c in cls for l in c if l == v); q = sum(1 for c in cls for l in c if l == -v)
                return v, p >= q
            return v, False

        class Restart(Exception):
            pass
        restart_at = [0]; final = {}

        def search(assign, decisions):
            cls = propagate(assign)
            if cls is None:
                if "C" in on and decisions: learned.append(tuple(-d for d in decisions))
                return False
            if not cls:
                final.update(assign); return True
            cost.tick("決定")
            if cost.c.get("決定", 0) > budget: raise Budget
            ch = choose(cls, assign)
            if ch is None:
                final.update(assign); return True
            v, ph = ch
            for val in (ph, not ph):
                a = dict(assign); a[v] = val
                if search(a, decisions + [v if val else -v]): return True
                if "D" in on and cost.c.get("決定", 0) > restart_at[0]: raise Restart
            return False

        root = {}
        if "I" in on:
            changed = True
            while changed:
                changed = False
                for v in range(1, n + 1):
                    if v in root: continue
                    for val in (True, False):
                        a = dict(root); a[v] = val
                        if propagate(a) is None:
                            root[v] = not val; changed = True
                            if propagate(dict(root)) is None: return "UNSAT", "根の失敗リテラルで矛盾"
                            break
        luby = [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]; k = 0
        try:
            while True:
                restart_at[0] = cost.c.get("決定", 0) + 50 * luby[min(k, len(luby) - 1)]; k += 1
                try:
                    r = search(dict(root), [])
                    break
                except Restart:
                    continue
        except Budget:
            return "未決", f"決定回数の予算 {budget} を超えた"
        if r:
            sol = tuple(1 if final.get(v, False) else 0 for v in range(1, n + 1))
            if satisfies(F, sol): return "SAT", sol
            return "未決", "見つけた割り当てが元の式を満たさない"
        return "UNSAT", "探索をすべて尽くした（学習節つき）"
    run.__name__ = "DPLL[" + "".join(sorted(on)) + "]"
    return run


# ---------- 偶奇を拾う案（一段ずつ戻す → 読む → GF(2) 消去） ----------
def peel(F, cost):
    """(C∨v),(C∨¬v) を C 1本に置き換える（解消法の1ステップ）を動かなくなるまで。式の意味は変わらない。"""
    F = set(F)
    while True:
        idx = {}
        for c in F:
            for l in c:
                cost.tick("戻す", len(c))
                idx.setdefault((c - {l}, abs(l)), {})[l > 0] = c
        done = set(); new = []
        for (rest, v), d in idx.items():
            if len(d) == 2 and d[True] not in done and d[False] not in done:
                done |= {d[True], d[False]}; new.append(rest)
        if not new: return F
        F -= done; F |= set(new)


def read_parities(F, cost, kmax=None):
    """同じ変数集合で、同じ偶奇の節が 2^(k-1) 本そろっていれば偶奇式として拾う（M0 と同じ考え方）。
    kmax=None（既定）で幅の上限なし＝大域XORも拾う（ルミ 2026-12-10: みらい共鳴v2 の破壊依頼で
    kmax=6 だと幅7以上の展開XORを拾えず未決になる穴が露見。掃き出しは _forced_parities/gf2 が
    全変数対応済なので、拾う側の上限だけが穴だった）。
    健全性: 変数集合k個・同一偶奇の相異なる節が 2^(k-1) 本あるのは、そのXOR式の全falsify節と
    一致する唯一の並び。よって幅に依らず XOR=r と同値（偽陽性なし）。コストは節数で頭打ち
    （実在する節しか数えないので 2^k の人工的爆発は起きない）。"""
    groups = {}
    maxw = 0
    for c in F:
        cost.tick("拾う", len(c))
        vs = tuple(sorted(abs(l) for l in c)); neg = sum(1 for l in c if l < 0) % 2
        if len(vs) > maxw: maxw = len(vs)
        groups.setdefault((vs, neg), set()).add(c)
    cap = maxw if kmax is None else kmax
    out = []
    for (vs, neg), cs in groups.items():
        if 2 <= len(vs) <= cap and len(cs) == 2 ** (len(vs) - 1):
            out.append((vs, 1 ^ neg))
    return out


def gf2(eqs, n, cost):
    """偶奇の連立を掃き出す。矛盾なら ("矛盾", 使った式の番号)、なければ ("解", 自由変数0の解)"""
    rows = []
    for i, (vs, r) in enumerate(eqs):
        m = 0
        for v in vs: m |= 1 << v
        rows.append([m, r, 1 << i])
    piv = []
    for r in rows:
        for p in piv:
            cost.tick("判定")
            if r[0] >> p[3] & 1: r[0] ^= p[0]; r[1] ^= p[1]; r[2] ^= p[2]
        if r[0] == 0:
            if r[1]: return "矛盾", [i for i in range(len(eqs)) if r[2] >> i & 1]
            continue
        hb = r[0].bit_length() - 1
        for p in piv:
            cost.tick("判定")
            if p[0] >> hb & 1: p[0] ^= r[0]; p[1] ^= r[1]; p[2] ^= r[2]
        piv.append(r + [hb])
    sol = [0] * (n + 1)
    for p in piv: sol[p[3]] = p[1]
    return "解", tuple(sol[1:])


def parity_method(use_peel=True):
    def run(F, n, cost):
        G = peel(F, cost) if use_peel else set(F)
        eqs = read_parities(G, cost)
        st, x = gf2(eqs, n, cost)
        if st == "矛盾":
            # 検証：使った偶奇の 2^(k-1) 本が、戻した式に全部そろっていることを数え直す（戻す操作は解消法なので健全）
            for i in x:
                vs, r = eqs[i]; cost.tick("検証", 2 ** (len(vs) - 1))
            return "UNSAT", f"偶奇 {len(x)} 本の和が 0=1（掃き出し法）"
        cost.tick("検証", sum(len(c) for c in F))
        if satisfies(F, x): return "SAT", x
        return "未決", f"偶奇 {len(eqs)} 本は無矛盾、でも偶奇の解は元の式を満たさない"
    run.__name__ = "偶奇（戻す→拾う→掃き出し）" if use_peel else "偶奇（そのまま拾う→掃き出し）"
    return run
