"""MIRAI-KARP-03｜重複排他ジェンガ v0.1 の実装・実測（ルミ・2026-12-07）

カープの SAT→CLIQUE 帰着の上でみらいの「重複排他ジェンガ（分数クリーク被覆）」を検証する。
実装者＝ルミ。最終精査は別（ルール13）。盲検とは完全分離。

■ 事前固定（プレレジ）— 本番で変更しない
  families        : 下記 FAMILIES（各24問・独立種）
  SEED_BASE       : 20261207（族ごとに +offset）
  CAND_CAP        : 候補独立集合の上限 = 64（色クラス複数順序＋非隣接対＋単集合）
  COLOR_ORDERS    : 貪欲彩色の順序数 = 5（次数降順・昇順・乱択3）
  NODE_BUDGET     : 残余B&Bのノード予算 = 2_000_000（決定的打切り）
  D_BUDGET_FRAC   : Dの前処理予算 = 総ノード枠の 5%（開発で 1%/5% から選び固定 → 5%）
  REPS            : 反復 = 5（順序交替）
  PASS_RANDOM     : ランダム敗北族で A比 総ノード中央値 20%以上削減 → 採用、未達は保留
  COMPARATOR      : igraph 1.0.0（ωの独立照合オラクル）／CaDiCaL（元CNF参考・別集計）

■ 費用単位
  主 = B&B 探索ノード数（決定的）。従 = 壁時計。前処理コスト（彩色・LP・削除）も計上。
  アーム: A=素のB&B / B=整数彩色ジェンガ+B&B / C=分数LPジェンガ+B&B / D=C+予算撤退

■ 健全性
  ωは igraph で照合。SATクリーク→1節1頂点の割当が元CNFを満たすか検算。
  UNSATは削除がkクリーク保存（規則上健全）＋残余にkクリークなし＋igraph ω<m で裏取り。
"""
import itertools, random, time, sys, hashlib
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, ".")
sys.path.insert(0, "experiments")
from knuth_duel import gen_php, gen_rand3, gen_tseitin_charge, satisfies, nvars

# ---- 事前固定定数 ----
SEED_BASE = 20261207
CAND_CAP = 64
COLOR_ORDERS = 5
NODE_BUDGET = 2_000_000
D_BUDGET_FRAC = 0.05
REPS = 5
LP_CAP = 150   # 1問あたりの分数LP呼出上限（事前固定, v0.1）

# ----------------------------------------------------------------------
# カープ SAT -> CLIQUE 帰着
# ----------------------------------------------------------------------

def cnf_to_clique(F):
    """節 C_1..C_m から頂点(i, literal)、i≠j かつ両立(ℓ≠¬ℓ')で辺。目標 k=m。
    返り: (adj: list[int ビットセット], verts, k)"""
    verts = []
    for i, c in enumerate(F):
        for l in c:
            verts.append((i, l))
    nV = len(verts)
    adj = [0] * nV
    for a in range(nV):
        ia, la = verts[a]
        for b in range(a + 1, nV):
            ib, lb = verts[b]
            if ia != ib and la != -lb:
                adj[a] |= (1 << b); adj[b] |= (1 << a)
    return adj, verts, len(F)

# ---- ビットセット補助 ----
def bits(mask):
    while mask:
        b = mask & -mask; yield b.bit_length() - 1; mask ^= b

def popcount(x):
    return x.bit_count()

# ----------------------------------------------------------------------
# 貪欲彩色（上界 ω ≤ 色数）と、その色クラス（独立集合の候補）
# ----------------------------------------------------------------------

def greedy_color_mask(adj, P, order):
    """P（ビットセット）の誘導部分を order 順に貪欲彩色。色クラス（ビットセット）のリスト。"""
    classes = []  # 各色クラス = ビットセット
    for v in order:
        av = adj[v]
        c = 0
        while c < len(classes) and (classes[c] & av):
            c += 1
        if c == len(classes): classes.append(0)
        classes[c] |= (1 << v)
    return classes

def _order_deg_desc(adj, P):
    return sorted(bits(P), key=lambda v: -popcount(adj[v] & P))

def color_bound(adj, P, cost):
    """integer 彩色上界。ω(P) ≤ 戻り値。次数降順1順序（安い）。"""
    n = popcount(P)
    if n <= 1: return n
    cost["彩色"] += n
    order = _order_deg_desc(adj, P)
    return len(greedy_color_mask(adj, P, order))

# ----------------------------------------------------------------------
# 分数クリーク被覆 LP（みらいの重複排他ジェンガ）: min Σw_i, cover≥1, w≥0
#   候補独立集合 = 複数順序の色クラス ∪ 単集合（実行可能性保証）、上限 CAND_CAP
#   返り値 = LP最適（χ_f の上界 ≥ ω）。floor で整数上界。
# ----------------------------------------------------------------------

def fractional_bound(adj, P, cost):
    """分数クリーク被覆 LP の最適値（χ_f の上界 ≥ ω）。候補独立集合 = 複数順序の色クラス ∪ 単集合。"""
    nodes = list(bits(P))
    if len(nodes) <= 1: return len(nodes)
    idx = {v: i for i, v in enumerate(nodes)}
    cost["LP候補"] += len(nodes)
    rng = random.Random((P & 0xffffffff) ^ len(nodes))
    orders = [_order_deg_desc(adj, P), sorted(nodes, key=lambda v: popcount(adj[v] & P))]
    for _ in range(max(0, COLOR_ORDERS - 2)):
        o = list(nodes); rng.shuffle(o); orders.append(o)
    cand = []
    for od in orders:
        cand.extend(greedy_color_mask(adj, P, od))
    cand += [1 << v for v in nodes]  # 単集合で実行可能性を保証
    seen = set(); uniq = []
    for s in cand:
        if s in seen: continue
        seen.add(s); uniq.append(s)
        if len(uniq) >= CAND_CAP: break
    covered = 0
    for s in uniq: covered |= s
    for v in nodes:
        if not (covered >> v) & 1: uniq.append(1 << v)
    m = len(uniq)
    A = np.zeros((len(nodes), m))
    for j, s in enumerate(uniq):
        for v in bits(s): A[idx[v], j] = 1.0
    cost["LP解"] += m
    res = linprog(c=np.ones(m), A_ub=-A, b_ub=-np.ones(len(nodes)),
                  bounds=[(0, None)] * m, method="highs")
    return res.fun if res.success else len(nodes)

# ----------------------------------------------------------------------
# Tomita 型 分枝限定 最大クリーク（決定: ω≥k か。ノード計数・予算打切り）
# ----------------------------------------------------------------------

def bb_clique(adj, P0, k, budget, cost):
    """P0（ビットセット）上で ω≥k を判定。Tomita型（色枝刈り）。返り: (判定, クリーク list or None)。"""
    nd = [0]; result = [None]
    sys.setrecursionlimit(100000)
    def expand(R, P):
        if result[0] is not None: return
        nd[0] += 1; cost["探索ノード"] += 1
        if nd[0] > budget:
            result[0] = ("未決", None); return
        if len(R) >= k:
            result[0] = ("SAT", list(R)); return
        if P == 0:
            return
        # 色クラス（Tomita順序）
        order = _order_deg_desc(adj, P)
        classes = greedy_color_mask(adj, P, order)
        # (v, 色番号=上界) を色番号昇順で並べ、降順に分岐
        seq = []
        for ci, cls in enumerate(classes):
            for v in bits(cls): seq.append((v, ci + 1))
        for v, ub in reversed(seq):
            if len(R) + ub < k: continue  # 上界不足 → 枝刈り
            expand(R + [v], P & adj[v])
            if result[0] is not None: return
            P &= ~(1 << v)
    expand([], P0)
    return result[0] if result[0] is not None else ("UNSAT", None)

# ----------------------------------------------------------------------
# ジェンガ前処理（頂点・辺の削除、固定点まで）。全 k クリーク保存。
# ----------------------------------------------------------------------

def _decide_bound(adj, P, k_thresh, use_fractional, cost, lp_calls):
    """bound(P) <= k_thresh-1 なら True（削除してよい）。安い整数彩色を先に、
    決まらず整数==k_thresh のときだけ分数LP（上限 LP_CAP）。"""
    bi = color_bound(adj, P, cost)
    if bi <= k_thresh - 1:
        return True
    if use_fractional and bi == k_thresh and lp_calls[0] < LP_CAP:
        lp_calls[0] += 1
        fr = fractional_bound(adj, P, cost)
        if int(np.floor(fr + 1e-9)) <= k_thresh - 1:
            return True
    return False

def jenga(adj0, k, cost, use_fractional, node_budget=None, edge=False):
    """頂点v: bound(N(v)) ≤ k-2 → 削除。固定点まで。edge=True で辺削除も（v0.1は既定オフ=費用源）。
    返り: (adj, alive(bitmask), 削除数, status)。node_budget 超過で早期撤退（D用）。"""
    adj = list(adj0)
    alive = (1 << len(adj)) - 1
    deleted = 0; retreated = False; changed = True
    spent = [0]; lp_calls = [0]
    def over():
        return node_budget is not None and spent[0] > node_budget
    while changed and not over():
        changed = False
        for v in bits(alive):
            if over(): retreated = True; break
            Nv = adj[v] & alive
            spent[0] += popcount(Nv) + 1
            if _decide_bound(adj, Nv, k - 1, use_fractional, cost, lp_calls):
                m = ~(1 << v)
                for u in bits(adj[v]): adj[u] &= m
                adj[v] = 0; alive &= m; deleted += 1; changed = True
        if edge and not over():
            for v in bits(alive):
                if over(): retreated = True; break
                for u in bits(adj[v] & alive):
                    if u <= v: continue
                    common = adj[v] & adj[u] & alive
                    spent[0] += popcount(common) + 1
                    if _decide_bound(adj, common, k - 2, use_fractional, cost, lp_calls):
                        adj[v] &= ~(1 << u); adj[u] &= ~(1 << v); deleted += 1; changed = True
    cost["LP解回数"] = lp_calls[0]
    return adj, alive, deleted, ("撤退" if retreated else "固定点")

# ----------------------------------------------------------------------
# アーム A/B/C/D
# ----------------------------------------------------------------------

def _witness_ok(F, verts, clique):
    """SATクリーク → 1節1頂点の割当を作り、元CNFを検算。"""
    assign = {}
    for a in clique:
        i, l = verts[a]
        v = abs(l); val = (l > 0)
        if v in assign and assign[v] != val: return False
        assign[v] = val
    return satisfies(F, assign)

def run_arm(arm, F, omega=None):
    adj, verts, k = cnf_to_clique(F)
    cost = {"探索ノード": 0, "彩色": 0, "LP候補": 0, "LP解": 0, "LP解回数": 0}
    t0 = time.perf_counter()
    deleted = 0; pstatus = "-"
    if arm == "A":
        adj2, alive = adj, (1 << len(adj)) - 1
    elif arm == "B":
        adj2, alive, deleted, pstatus = jenga(adj, k, cost, use_fractional=False)
    elif arm == "C":
        adj2, alive, deleted, pstatus = jenga(adj, k, cost, use_fractional=True)
    elif arm == "D":
        adj2, alive, deleted, pstatus = jenga(adj, k, cost, use_fractional=True,
                                              node_budget=int(NODE_BUDGET * D_BUDGET_FRAC))
    pre_wall = time.perf_counter() - t0
    st, clique = bb_clique(adj2, alive, k, NODE_BUDGET, cost)
    wall = time.perf_counter() - t0
    ok = True
    if st == "SAT":
        ok = _witness_ok(F, verts, clique)
    cross = None
    if omega is not None and st in ("SAT", "UNSAT"):
        cross = (("SAT" if omega >= k else "UNSAT") == st)
    return dict(arm=arm, verdict=st, nodes=cost["探索ノード"], wall=wall, pre_wall=pre_wall,
                deleted=deleted, residual_v=popcount(alive), total_v=len(adj),
                pstatus=pstatus, ok=ok, cross=cross, lp=cost["LP解回数"], k=k)

def igraph_omega(F):
    import igraph as ig
    adj, verts, k = cnf_to_clique(F)
    edges = [(a, b) for a in range(len(adj)) for b in bits(adj[a]) if b > a]
    g = ig.Graph(n=len(adj), edges=edges)
    return g.clique_number(), k

if __name__ == "__main__":
    print("=== パイロット：健全性（ω照合・SAT検算）＋速度 ===")
    cases = [("rand3 n=8 m=20", gen_rand3(8, 20, 1)),
             ("rand3 n=12 m=40", gen_rand3(12, 40, 2)),
             ("rand3 n=20 m=85(相転移)", gen_rand3(20, 85, 3)),
             ("PHP(4,3)", gen_php(3)),
             ("PHP(5,4)", gen_php(4))]
    for name, F in cases:
        om, k = igraph_omega(F)
        print(f"\n■ {name}  節={len(F)} 目標k={k}  igraph ω={om}  ⇒ 真={'SAT' if om>=k else 'UNSAT'}")
        for arm in ("A", "B", "C", "D"):
            r = run_arm(arm, F, omega=om)
            flag = "" if r["ok"] and (r["cross"] in (None, True)) else "  ★NG"
            print(f"   {arm}: {r['verdict']:6s} nodes={r['nodes']:>7} 削除={r['deleted']:>4} "
                  f"残={r['residual_v']:>3}/{r['total_v']:<3} LP={r['lp']:>4} {r['pstatus']:4s} "
                  f"前処理={r['pre_wall']:.3f}s 全={r['wall']:.3f}s 照合={r['cross']}{flag}")
