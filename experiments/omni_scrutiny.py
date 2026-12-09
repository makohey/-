"""悪魔ちゃん『万象』の公平精査（忖度禁止）（ルミ・2026-12-10）
万象が「円卓v3まで未決→初めてSAT 6.9秒/17,989コンフリクト」としたラムジー(4,4)17 を、
ルミが既に搭載済みの fallback="cdcl"（産業用CaDiCaL委譲）で回し、万象の自前Python CDCLと比べる。
問い：万象の射程拡大は「新しい発想」か、それとも「既存CDCLの再実装」か。
"""
import sys, time
from itertools import combinations
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from pnplab.roundtable import roundtable
from pysat.solvers import Solver

def ramsey_cnf(n, s, t):
    """n頂点の完全グラフの辺を赤/青に2彩色。赤K_s も 青K_t も作らない割当が在るか。
    変数 = 各辺(i,j) が赤なら真・青なら偽。R(s,t)>n ⟺ SAT。"""
    edge = {}
    for a, (i, j) in enumerate(combinations(range(n), 2)):
        edge[(i, j)] = a + 1
    F = []
    for S in combinations(range(n), s):      # 赤単色K_s禁止：少なくとも1辺は青(偽)
        F.append(tuple(-edge[(i, j)] for i, j in combinations(S, 2)))
    for T in combinations(range(n), t):      # 青単色K_t禁止：少なくとも1辺は赤(真)
        F.append(tuple(edge[(i, j)] for i, j in combinations(T, 2)))
    return F, len(edge)

def direct_cadical(F):
    t = time.perf_counter()
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        r = s.solve(); st = s.accum_stats()
        return ("SAT" if r else "UNSAT"), st.get("conflicts", 0), time.perf_counter() - t

if __name__ == "__main__":
    print("=== 万象 公平精査：ラムジー(4,4)17 ===")
    print("万象の報告値: SAT 6.9秒・17,989コンフリクト（自前Python CDCL）\n")
    F, nv = ramsey_cnf(17, 4, 4)
    print(f"R(4,4)17 CNF: 変数{nv} 節{len(F)}  （R(4,4)=18 なので17はSATのはず）\n")

    v0, c0, w0 = direct_cadical(F)
    print(f"① 直接CaDiCaL（産業用C）        : {v0}  コンフリクト{c0:,}  {w0:.3f}秒")

    t = time.perf_counter()
    v1, why, cost = roundtable(F, nv, budget=200_000, allow_split=False, fallback="cdcl")
    w1 = time.perf_counter() - t
    print(f"② ルミ円卓 fallback=cdcl（搭載済）: {v1}  {w1:.3f}秒  委譲{cost.c.get('CDCL委譲',0)}回")

    print(f"\n比較: 万象(自前Python CDCL) 6.9秒 / 17,989コンフリクト")
    print(f"      既存CaDiCaL委譲        {w0:.3f}秒 / {c0:,}コンフリクト")
