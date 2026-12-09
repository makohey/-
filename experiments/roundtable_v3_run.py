"""円卓v3の精査：自前探索補強 vs CDCL委譲（ルミ・2026-12-09）
悪魔ちゃんv3の結論「自前探索の部品足し算ではCDCLに届かない／足腰は既存CDCLに任せる」を独立検証。
アーム: v1(往復のみ) / v2(往復+自前分割) / v3教訓(往復+CDCL委譲)。
狙い: 混合リレー・PHPは往復で即(全アーム同じ)。ランダム/硬いUNSATで自前分割(v2)が詰まり、
      CDCL委譲が射程を広げるか。= 「v3の自前補強は見送り、CDCL委譲は搭載」の判断材料。
"""
import sys, time
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from pnplab.roundtable import roundtable
from pnplab.core import nvars
from knuth_duel import gen_php, gen_tseitin_charge, gen_rand3
from karp_roundtable import gen_mix_relay
from pysat.solvers import Solver

def truth(F):
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        return "SAT" if s.solve() else "UNSAT"

def arm(F, n, **kw):
    t = time.perf_counter()
    v, why, c = roundtable(F, n, budget=50_000, **kw)
    return v, c.c.get("領域", 0), time.perf_counter() - t

def run(tag, F):
    n = nvars(F); tv = truth(F)
    v1 = arm(F, n, allow_split=False)
    v2 = arm(F, n, allow_split=True)
    v3 = arm(F, n, allow_split=False, fallback="cdcl")
    def ok(r): return r[0] == tv or r[0] == "未決"
    flag = "" if all(ok(r) for r in (v1, v2, v3)) else "  ★検算NG"
    print(f"■ {tag}  真={tv}{flag}")
    print(f"   v1往復のみ   : {v1[0]:5s} 領域{v1[1]:>6} {v1[2]:.3f}s")
    print(f"   v2往復+自前分割: {v2[0]:5s} 領域{v2[1]:>6} {v2[2]:.3f}s")
    print(f"   v3教訓 往復+CDCL委譲: {v3[0]:5s} 領域{v3[1]:>3} {v3[2]:.3f}s")

if __name__ == "__main__":
    print("=== 円卓v3精査：自前探索補強 vs CDCL委譲 ===\n")
    print("[構造を読む目が効く：往復で即（全アーム同じはず）]")
    run("混合リレー h=5", gen_mix_relay(5))
    run("PHP(7,6)", gen_php(6))
    run("Tseitin-UNSAT k=60", gen_tseitin_charge(60, 3, want_sat=False)[0])
    print("\n[構造が無い/薄い：自前探索の限界が出る所]")
    run("ランダムUNSAT n=14 m=60", gen_rand3(14, 60, 7))
    run("ランダムUNSAT n=16 m=68", gen_rand3(16, 68, 9))
    run("ランダムSAT n=30 m=120", gen_rand3(30, 120, 3))
    print("\n[硬いUNSAT：自前分割が領域爆発する所]")
    run("PHP(9,8)", gen_php(8))
