"""円卓エンジンの独立再現＋v1/v2比較（ルミ・2026-12-09）
悪魔ちゃんのv2「領域台帳」をルミの円卓エンジンで独立再現し、v1(往復のみ)とv2(往復+分割)を比較。
族: 偶奇→数え上げ混合リレー(往復でしか決まらない) / parity-pair近似 / PHP / Tseitin / ランダム。
健全性: 真の判定は CaDiCaL で照合。
"""
import sys, itertools
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from pnplab.roundtable import roundtable
from pnplab.core import nvars
from knuth_duel import gen_php, gen_tseitin_charge, gen_rand3
from karp_roundtable import gen_mix_relay
from pysat.solvers import Solver

def truth(F):
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        return "SAT" if s.solve() else "UNSAT"

def parity_pair(nvar, seed, unsat):
    """偶奇系＋殺し節（悪魔ちゃんの parity-pair 近似）：小XOR群＋2節で解を潰す。"""
    import random
    rng = random.Random(seed); F = []
    # XOR 群（偶奇構造）
    for _ in range(nvar):
        vs = rng.sample(range(1, nvar + 1), 3)
        rhs = rng.randint(0, 1)
        for bits in itertools.product((0, 1), repeat=3):
            if sum(bits) % 2 != rhs:
                F.append(tuple(-v if b else v for v, b in zip(vs, bits)))
    # 殺し節（2節）で解空間を削る
    kills = 8 if unsat else 5
    for _ in range(kills):
        a, b = rng.sample(range(1, nvar + 1), 2)
        F.append((-a, -b))
    return F

def run(tag, F):
    n = nvars(F); tv = truth(F)
    v1, w1, c1 = roundtable(F, n, allow_split=False)
    v2, w2, c2 = roundtable(F, n, allow_split=True, budget=200_000)
    ok1 = (v1 == tv) or v1 == "未決"
    ok2 = (v2 == tv)
    flag = "" if (ok1 and ok2) else "  ★検算NG"
    print(f"■ {tag}  真={tv}")
    print(f"   v1(往復のみ)={v1:5s} 領域={c1.c.get('領域',0)}  |  v2(往復+分割)={v2:5s} 領域={c2.c.get('領域',0)}{flag}")

if __name__ == "__main__":
    print("=== 円卓 v1/v2 独立再現・比較 ===\n")
    print("[往復でしか決まらない混合リレー]")
    for h in (4, 5, 6):
        run(f"混合リレー h={h}", gen_mix_relay(h))
    print("\n[parity-pair 近似（悪魔ちゃんのv2作例）]")
    run("parity-pair-UNSAT n=5", parity_pair(5, 1, unsat=True))
    run("parity-pair-SAT n=5", parity_pair(5, 2, unsat=False))
    print("\n[構造むき出し（v1でも落ちるはず）]")
    run("PHP(6,5)", gen_php(5))
    run("Tseitin-UNSAT k=40", gen_tseitin_charge(40, 3, want_sat=False)[0])
    print("\n[対照：構造なし]")
    run("ランダム3-SAT n=30", gen_rand3(30, 128, 3))
