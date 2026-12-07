"""MIRAI-KARP-04 盲検独立再現（ルミ・2026-12-07）
みらいの「三段連携 8/8」は hと長節長を作問側から事前に与えた＝完全盲検でない（みらい自認）。
ここでは h も「PHP由来」という情報も伏せ、クリークグラフの隣接行列だけを解答側に渡す。
問い：盲目の解答側は、三角形復元→自動専門処理で暴けるか？ それとも h を知らないと解けないか？
"""
import sys, time, random
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from karp_clique import cnf_to_clique, bits, popcount
from karp04_triangle import recover_from_graph, solve
from knuth_duel import gen_php, nvars
from pnplab.easy import engine, ALL
from pnplab.core import Cost
from pysat.solvers import Solver

LAB = engine(ALL)

def exact3_encode(F, aux_start):
    """みらい準拠の exact-3 化：幅3はそのまま、二節(a∨b)→(a∨b∨z)(a∨b∨¬z)、
    長節(幅≥4)→補助変数鎖。充足可能性保存。"""
    F3 = []; nx = aux_start
    for c in F:
        c = list(c)
        k = len(c)
        if k == 3:
            F3.append(tuple(c))
        elif k == 2:
            nx += 1; z = nx
            F3.append((c[0], c[1], z)); F3.append((c[0], c[1], -z))
        elif k == 1:
            nx += 1; y = nx; nx += 1; w = nx
            F3 += [(c[0], y, w), (c[0], -y, w), (c[0], y, -w), (c[0], -y, -w)]
        else:  # k>=4 鎖
            nx += 1; y = nx
            F3.append((c[0], c[1], y)); prev = y
            for i in range(2, k - 2):
                nx += 1; y = nx; F3.append((-prev, c[i], y)); prev = y
            F3.append((-prev, c[k - 2], c[k - 1]))
    return F3, nx

def shuffle_graph(adj, seed):
    """頂点番号の意味を消す（グラフだけ渡す＝ラベルを隠す）。"""
    V = len(adj); perm = list(range(V)); random.Random(seed).shuffle(perm)
    newadj = [0] * V
    for v in range(V):
        for u in bits(adj[v]):
            newadj[perm[v]] |= (1 << perm[u])
    return newadj

def lab_on(F):
    """復元CNFにラボの簡単さエンジン（数え上げ/偶奇/Horn等）を盲目で当てる。"""
    n = nvars(F); cost = Cost()
    try:
        st, why = LAB([frozenset(c) for c in F], n, cost)
    except Exception as e:
        return "例外", str(e), cost.total()
    return st, (why if isinstance(why, str) else "model"), cost.total()

def cadical_effort(F):
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        s.conf_budget(2_000_000); r = s.solve_limited()
        st = s.accum_stats()
        v = "UNSAT" if r is False else ("SAT" if r else "打切り")
        return v, st.get("conflicts", 0)

if __name__ == "__main__":
    print("=== 盲検：h も PHP由来も伏せ、グラフだけ渡す ===")
    print("（みらいは h を知って穴クリーク分割をassert。ここでは解答側は何も知らない）\n")
    for h in (3, 4, 5):
        F = gen_php(h)                       # PHP(h+1,h)、真はUNSAT
        F3, _ = exact3_encode(F, nvars(F))   # exact-3 化（みらい符号化）
        v_true, _ = cadical_effort(F3)       # exact3化の真の判定
        adj, verts, k = cnf_to_clique(F3)
        V = len(adj)
        adjS = shuffle_graph(adj, seed=100 + h)   # ラベルを隠す
        t0 = time.perf_counter()
        ok, Frec, why = recover_from_graph(adjS, V)
        rec_wall = time.perf_counter() - t0
        print(f"■ PHP({h+1},{h}) をexact3化 → V={V} 節={len(F3)}  真={v_true}")
        if not ok:
            print(f"   盲検復元: ✗ {why}\n")
            continue
        v_rec, _ = cadical_effort(Frec)
        preserve = "一致" if v_rec == v_true else "★不一致"
        # 盲目で専門処理（ラボ数え上げ/偶奇）が発火するか
        lab_st, lab_why, lab_ops = lab_on(Frec)
        # 盲目でCDCLに渡した費用（＝専門処理が効かないと指数で詰まる想定）
        cdcl_v, cdcl_conf = cadical_effort(Frec)
        print(f"   盲検復元: ✓ ({why}) 復元秒={rec_wall:.3f}  充足可能性保存={preserve}")
        print(f"   盲目で専門処理(ラボ)を当てる → {lab_st}  ({lab_why})  ops={lab_ops:,}")
        print(f"   盲目でCDCLに渡す → {cdcl_v}  衝突={cdcl_conf:,}")
        print()
