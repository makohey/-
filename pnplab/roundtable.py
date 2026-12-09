"""円卓（roundtable）エンジン — 研究所の共通計算機（ルミ・2026-12-09）

悪魔ちゃんの統合武器「円卓」＋v2「領域台帳」を、進化可能な1つのエンジンにまとめた。
設計の3本柱:
  1. プラグイン式チャネル : 各部品(単位伝播/偶奇/数え上げ/…)を同じ形にそろえ、後から足せる
  2. 関係伝播(往復)       : チャネルが出した含意(固定値・関係)を台帳に足し、固定点まで回す
                            ← ルミの実測(karp_roundtable)で「偶奇→数え上げ」が直列を超えた所
  3. 領域台帳＋被覆       : 詰まったら領域(部分割当)を2分割。全領域が死ねばUNSAT(被覆)
モード:
  roundtable(..., allow_split=False) = v1(往復のみ。詰まれば未決)
  roundtable(..., allow_split=True)  = v2(往復＋領域分割＝探索。最悪は指数)
健全性: SATは必ず元式で検証。UNSATは各領域の死因(空節/偶奇0=1/鳩>巣)が健全な証明書。

チャネルの形:  channel(F0, assign, cost) -> (status, info)
  status "UNSAT"   : この割当では死（info=死因の文字列）
  status "implied" : info = {var: bool}  新しく確実に言える固定値
  status "none"    : 何も足せない
新しいチャネルはこの形で書いて channels に足すだけ（＝進化点）。
"""
from .core import Cost, satisfies, nvars
from .easy import propagate, simplify, matching_unsat
from .methods import peel, read_parities


# ---------- チャネル（部品） ----------

def unit_channel(F0, assign, cost):
    """単位伝播：強制される値を広げる。矛盾なら死。"""
    val = propagate(F0, dict(assign), cost)
    if val is None:
        return "UNSAT", "単位伝播で矛盾"
    new = {v: b for v, b in val.items() if v not in assign}
    return ("implied", new) if new else ("none", None)


def _forced_parities(eqs):
    """偶奇式のGF(2)掃き出し。返り: {var: 0/1} 強制される変数、または None（0=1 矛盾）。"""
    piv = {}  # var -> (mask, rhs)
    for vs, r in eqs:
        mm = 0
        for v in vs:
            mm |= (1 << v)
        rr = r
        for pv, (pm, pr) in piv.items():
            if (mm >> pv) & 1:
                mm ^= pm; rr ^= pr
        if mm == 0:
            if rr:
                return None
            continue
        hb = mm.bit_length() - 1
        for pv in list(piv):
            pm, pr = piv[pv]
            if (pm >> hb) & 1:
                piv[pv] = (pm ^ mm, pr ^ rr)
        piv[hb] = (mm, rr)
    return {pv: pr for pv, (pm, pr) in piv.items() if pm == (1 << pv)}


def parity_channel(F0, assign, cost):
    """偶奇(GF(2))：解消法で偶奇式を拾い、掃き出して強制される変数を出す。0=1 なら死。
    ここが関係伝播の肝 — 単位伝播では出ない固定値を他チャネルへ渡す。"""
    G = simplify(F0, dict(assign))
    if frozenset() in G:
        return "UNSAT", "空節"
    # peel前（完全展開された広い大域XORはここで拾える）とpeel後（狭いTseitin鎖XORは
    # 解消法で浮いてここで拾える）の両方から偶奇式を集めて合流する。
    # ルミ 2026-12-10: peelだけだと幅の広い展開XORを食い潰して未決になる穴があった
    # （みらい共鳴v2 の破壊依頼で露見）。両取りが本来の全変数GF(2)掃き出し。
    Gp = peel(set(G), cost)
    seen = set(); eqs = []
    for src in (set(G), Gp):
        for vs, r in read_parities(src, cost):
            key = (vs, r)
            if key not in seen:
                seen.add(key); eqs.append((vs, r))
    if not eqs:
        return "none", None
    forced = _forced_parities(eqs)
    if forced is None:
        return "UNSAT", "偶奇が 0=1（GF(2)掃き出し）"
    new = {v: bool(val) for v, val in forced.items() if v not in assign}
    return ("implied", new) if new else ("none", None)


def counting_channel(F0, assign, cost):
    """数え上げ(Hall)：鳩＞巣なら死。含意は出さない（UNSAT専用）。"""
    G = simplify(F0, dict(assign))
    if frozenset() in G:
        return "UNSAT", "空節"
    if matching_unsat(set(G), cost):
        return "UNSAT", "数え上げ（鳩＞巣のマッチング）"
    return "none", None


DEFAULT_CHANNELS = [unit_channel, parity_channel, counting_channel]


# ---------- 領域分割のための変数選択（差し替え可能＝進化点） ----------

def pick_frequent(G, n, assign):
    cnt = {}
    for c in G:
        for l in c:
            v = abs(l)
            if v not in assign:
                cnt[v] = cnt.get(v, 0) + 1
    if not cnt:
        return None
    return max(cnt, key=cnt.get)


# ---------- 円卓エンジン本体 ----------

def _cdcl_residual(G, F0, assign, n, cost):
    """残余 G を既存CDCL(CaDiCaL)に委譲（悪魔ちゃんv3の教訓：足腰は既存探索に任せる）。
    往復で得た assign は全て健全な強制なので、残余の判定がそのまま全体の判定になる。"""
    from pysat.solvers import Solver
    cost.tick("CDCL委譲", 1)
    if not G:
        full = tuple(1 if assign.get(v, False) else 0 for v in range(1, n + 1))
        return ("SAT", full, cost) if satisfies(F0, full) else None
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in G]) as s:
        r = s.solve()
        if r is False:
            return ("UNSAT", "往復の強制の下で残余がCDCLでUNSAT", cost)
        model = {abs(l): (l > 0) for l in s.get_model()}
        full = tuple(1 if (assign.get(v, model.get(v, False))) else 0 for v in range(1, n + 1))
        return ("SAT", full, cost) if satisfies(F0, full) else None


def roundtable(F, n=None, channels=None, budget=200_000, allow_split=True,
               pick=pick_frequent, trace=None, fallback=None):
    """返り: (判定, 根拠/解, Cost)。判定 ∈ {SAT, UNSAT, 未決}。
    allow_split=False → v1（往復のみ）、True → v2（往復＋領域分割）。
    fallback="cdcl" → 往復で詰まったら残余を既存CDCLへ委譲（構造を読む目＋既存の足腰）。"""
    F0 = [frozenset(c) for c in F]
    n = n or nvars(F0)
    channels = channels or DEFAULT_CHANNELS
    cost = Cost()
    nodes = 0
    stack = [dict()]          # 領域 = 部分割当(var->bool)
    nogoods = []              # 死んだ領域の記録（被覆の証跡）
    undecided = False
    while stack:
        assign = dict(stack.pop())
        nodes += 1
        cost.tick("領域", 1)
        if nodes > budget:
            return "未決", f"予算 {budget:,} 領域に到達", cost
        # --- 往復：固定点まで全チャネルの含意を集める（関係伝播） ---
        dead = None; changed = True
        while changed:
            changed = False
            for ch in channels:
                st, info = ch(F0, assign, cost)
                if st == "UNSAT":
                    dead = (ch.__name__, info); break
                if st == "implied" and info:
                    assign.update(info); changed = True
                    if trace is not None:
                        trace.setdefault("含意", 0)
                        trace["含意"] += len(info)
            if dead:
                break
        if dead:
            nogoods.append(frozenset((-v if b else v) for v, b in assign.items()))
            if trace is not None:
                trace.setdefault("死因:" + dead[0], 0); trace["死因:" + dead[0]] += 1
            continue
        # --- 生存：全節を満たしたか ---
        G = simplify(F0, assign)
        if not G:
            full = tuple(1 if assign.get(v, False) else 0 for v in range(1, n + 1))
            if satisfies(F0, full):
                return "SAT", full, cost
        # --- 未決領域：CDCL委譲 → 分割 → 止める の順 ---
        if fallback == "cdcl":
            res = _cdcl_residual(G, F0, assign, n, cost)
            if res is not None:
                return res
            continue   # この領域は死（残余UNSAT）
        if allow_split:
            v = pick(G, n, assign)
            if v is None:
                # 全変数決定済みだが解でない → この領域は死
                nogoods.append(frozenset((-vv if b else vv) for vv, b in assign.items()))
                continue
            stack.append({**assign, v: False})
            stack.append({**assign, v: True})
        else:
            undecided = True   # v1 は分割しない
    if undecided:
        return "未決", "往復のみでは固定点に達して止まった（v1）", cost
    return "UNSAT", f"全領域が死（被覆・ノーグッド {len(nogoods)} 件）", cost


def engine_v1(**kw):
    kw["allow_split"] = False
    return lambda F, n=None: roundtable(F, n, **kw)


def engine_v2(**kw):
    kw["allow_split"] = True
    return lambda F, n=None: roundtable(F, n, **kw)
