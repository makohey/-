"""エルデシュ #7（covering systems 被覆合同系）を円卓で判定（ルミ・2026-12-09）
#7：異なる奇数の法だけで整数全体を覆う covering system が存在するか（$25・未解決）。
円卓で「解く」＝無限の予想の証明は不可。できるのは有限ケースの判定：
  法集合 M を固定し「余りの割り当てで周期 lcm(M) 上の全点を覆えるか」をSAT符号化して円卓で判定。
  SAT＝その法集合で covering 可能、UNSAT＝その法集合では穴が残る（覆えない）。
covering の "被覆" と 円卓の判定（全領域が死＝被覆）がダブルミーニングで噛み合う。
"""
import sys, time
from math import lcm
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from pnplab.roundtable import roundtable
from pnplab.core import nvars
from pysat.solvers import Solver

def covering_cnf(moduli):
    """法集合 moduli に対し『全点被覆する余り割り当てが在るか』のCNF。
    変数 x[(i,r)] = 法 moduli[i] の余りを r に選ぶ。"""
    var = {}; order = []
    def V(i, r):
        if (i, r) not in var:
            var[(i, r)] = len(var) + 1; order.append((i, r))
        return var[(i, r)]
    F = []
    for i, m in enumerate(moduli):
        F.append(tuple(V(i, r) for r in range(m)))          # 各法は余りを1つ以上
        for r in range(m):
            for r2 in range(r + 1, m):
                F.append((-V(i, r), -V(i, r2)))             # 高々1つ（exactly-one）
    L = lcm(*moduli)
    for j in range(L):                                       # 各点 j を少なくとも1つの法が覆う
        F.append(tuple(V(i, j % m) for i, m in enumerate(moduli)))
    return F, len(var), L

def truth(F):
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        return "SAT" if s.solve() else "UNSAT"

def run(moduli):
    F, nv, L = covering_cnf(moduli)
    recip = sum(1.0 / m for m in moduli)
    tv = truth(F)
    t = time.perf_counter()
    v, why, c = roundtable(F, nv, budget=200_000, allow_split=False, fallback="cdcl")
    wall = time.perf_counter() - t
    ok = (v == tv)
    kind = "奇数のみ" if all(m % 2 for m in moduli) else "偶数含む"
    print(f"■ M={moduli} [{kind}] 周期L={L} Σ(1/m)={recip:.3f} 変数{nv} 節{len(F)}")
    print(f"   真={tv}  円卓(+CDCL委譲)={v} {wall:.3f}s  検算{'OK' if ok else '★NG'}  — {'covering可能' if tv=='SAT' else '穴が残る（覆えない）'}")

if __name__ == "__main__":
    print("=== エルデシュ#7 covering systems を円卓で判定 ===\n")
    print("[古典例：偶数法を含む covering（検算：存在するはず）]")
    run([2, 3, 4, 6, 12])          # 既知の covering: 0,0,1,5,7 で全整数被覆
    print("\n[奇数のみ：小さい版は Σ(1/m)<1 で覆えない（穴が残る）はず]")
    run([3, 5])
    run([3, 5, 7])
    run([3, 5, 7, 9])
    run([3, 5, 7, 9, 11])
    print("\n[奇数のみ：Σ(1/m)>1 を満たす最小級（必要条件は超えるが…）]")
    run([3, 5, 7, 9, 11, 13, 15])
