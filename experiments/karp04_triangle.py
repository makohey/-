"""MIRAI-KARP-04｜三角形復元定理の実機確認（ルミ・2026-12-07）
みらいの定理：相異3変数・非トートロジーの exact-3SAT の標準 SAT->CLIQUE グラフ G について、
補グラフ H の三角形が節と一致する。→ グラフ G だけ（リテラル名も節も伏せる）から CNF 構造を復元できるか。
試験1：元の式を見せず、隣接行列だけから復元 → 再帰着一致 & 充足可能性保存を確認。SAT/UNSAT 両方。
非適合例（PHP の幅2節混在）も入れて、どこで止まるかを見る。
"""
import sys, time, random, itertools
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from karp_clique import cnf_to_clique, bits, popcount
from knuth_duel import gen_php, satisfies, nvars
from pysat.solvers import Solver

def gen_exact3(n, m, seed):
    """各節が相異3変数・非トートロジー（sampleで相異、符号ランダム）。"""
    rng = random.Random(seed); F = []
    for _ in range(m):
        vs = rng.sample(range(1, n + 1), 3)
        F.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
    return F

def complement_graph(adj, V):
    """G の補グラフ H（同頂点、G辺なし&異頂点で辺）。H辺=同節 or 相補。"""
    full = (1 << V) - 1
    H = []
    for v in range(V):
        H.append((full ^ adj[v] ^ (1 << v)) & full)  # 全頂点 - G近傍 - 自分
    return H

def recover_from_graph(adj, V):
    """グラフ(adj,V)だけから復元を試みる。返り: (ok, 復元CNF or None, 理由)。
    リテラル名・節情報は使わない（adj と V のみ）。"""
    if V % 3 != 0:
        return False, None, f"V={V} が3の倍数でない（exact-3でない）"
    m = V // 3
    H = complement_graph(adj, V)
    # H の三角形を全列挙
    tris = []
    for a in range(V):
        Ha = H[a]
        for b in bits(Ha):
            if b <= a: continue
            common = Ha & H[b]
            for c in bits(common):
                if c <= b: continue
                tris.append((a, b, c))
    # 互いに素で全頂点被覆・個数 m の三角形集合を貪欲に取る
    used = 0; chosen = []
    for (a, b, c) in tris:
        mask = (1 << a) | (1 << b) | (1 << c)
        if used & mask: continue
        chosen.append((a, b, c)); used |= mask
    if popcount(used) != V or len(chosen) != m:
        return False, None, f"三角形が節分割にならない（三角形{len(tris)}個→被覆{popcount(used)}/{V}・組{len(chosen)}≠m={m}）"
    # 節内辺を除いた残り（＝相補辺）で変数グループ化
    tri_edge = [0] * V
    for (a, b, c) in chosen:
        tri_edge[a] |= (1 << b) | (1 << c)
        tri_edge[b] |= (1 << a) | (1 << c)
        tri_edge[c] |= (1 << a) | (1 << b)
    comp_adj = [H[v] & ~tri_edge[v] for v in range(V)]  # 相補辺のみ
    # 連結成分＝変数、各成分を2色（符号）に塗る
    var_of = [-1] * V; sign_of = [0] * V; nvar = 0
    for s in range(V):
        if var_of[s] != -1: continue
        # BFS 2彩色
        var_of[s] = nvar; sign_of[s] = 0; stack = [s]; ok2 = True
        while stack:
            u = stack.pop()
            for w in bits(comp_adj[u]):
                if var_of[w] == -1:
                    var_of[w] = nvar; sign_of[w] = sign_of[u] ^ 1; stack.append(w)
                elif var_of[w] != nvar or sign_of[w] == sign_of[u]:
                    ok2 = False
        if not ok2:
            return False, None, "相補辺グラフが二部でない（符号復元不能）"
        nvar += 1
    # 復元CNF：各三角形→節、頂点のリテラル = (var_of+1) に符号
    G = []
    for (a, b, c) in chosen:
        cl = []
        for v in (a, b, c):
            lit = var_of[v] + 1
            cl.append(lit if sign_of[v] == 0 else -lit)
        G.append(tuple(cl))
    return True, G, f"三角形{len(tris)}→節{m}・変数{nvar}で復元"

def solve(F):
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        return "SAT" if s.solve() else "UNSAT"

def graph_iso_ok(F_orig, F_rec):
    """復元CNFを再帰着したグラフが元グラフと同型か（辺数・次数列で簡易照合）＋充足可能性一致。"""
    a1, _, _ = cnf_to_clique(F_orig); a2, _, _ = cnf_to_clique(F_rec)
    if len(a1) != len(a2): return False, "頂点数不一致"
    e1 = sorted(popcount(x) for x in a1); e2 = sorted(popcount(x) for x in a2)
    if e1 != e2: return False, "次数列不一致"
    return True, "次数列一致"

if __name__ == "__main__":
    print("=== 試験1：グラフだけから三角形復元（元の式・リテラル名は伏せる） ===\n")
    cases = []
    for seed in (1, 2, 3):
        cases.append((f"exact3 n=14 m=40 s{seed}", gen_exact3(14, 40, seed), True))
    for seed in (1, 2):
        cases.append((f"exact3 n=10 m=48(UNSAT寄) s{seed}", gen_exact3(10, 48, seed), True))
    cases.append(("PHP(4,3)[幅2混在・非適合]", gen_php(3), False))
    for name, F, conform in cases:
        adj, verts, k = cnf_to_clique(F); V = len(adj)
        t0 = time.perf_counter()
        ok, Frec, why = recover_from_graph(adj, V)
        rec_wall = time.perf_counter() - t0
        v_orig = solve(F)
        tag = "適合" if conform else "非適合(別集計)"
        print(f"■ {name}  V={V} m={len(F)}  [{tag}]")
        if not ok:
            print(f"   復元: ✗ {why}  （→ みらいの定理どおり適合外で止まる）  元CNF直接={v_orig}\n")
            continue
        v_rec = solve(Frec)
        iso_ok, iso_why = graph_iso_ok(F, Frec)
        match = "一致" if v_rec == v_orig else "★不一致"
        print(f"   復元: ✓ {why}  復元秒={rec_wall:.4f}")
        print(f"   再帰着同型: {iso_why}  充足可能性 元={v_orig}/復元={v_rec} → {match}\n")
