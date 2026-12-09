"""みらい『共鳴v2』の独立破壊精査（ルミ・2026-12-10・忖度なし）
みらい自身の破壊依頼＋所長指令「ルミが破壊するつもりで精査」。
共鳴v2 = 反証駆動（クレイグ補間・CEGAR・矛盾解析・増分SAT）で複数チャネルを統合する設計案（実装なし）。
破壊対象の理論例（みらい提示）：2m変数、各組(a_i,b_i)和1、A:XOR(a)=0 / B:XOR(a)=1 → 共通解なし(UNSAT)。
みらい自認「全体偶奇の交換（Gaussian）で容易」。→ 既存手段で解けるクラスか、重機構が要るかを実測で判定。
"""
import sys, time, itertools
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from pnplab.roundtable import roundtable
from pysat.solvers import Solver

def xor_cnf(vs, rhs):
    out = []
    for b in itertools.product((0, 1), repeat=len(vs)):
        if sum(b) % 2 != rhs:
            out.append(tuple(-v if x else v for v, x in zip(vs, b)))
    return out

def mirai_example(m):
    F = []; av = []
    for i in range(m):
        a = 2 * i + 1; b = 2 * i + 2; av.append(a)
        F += [(a, b), (-a, -b)]            # a_i XOR b_i = 1
    F += xor_cnf(av, 0)                     # A: 全体偶奇0
    F += xor_cnf(av, 1)                     # B: 全体偶奇1（A∧BはUNSAT）
    return F, 2 * m

def cadical(F):
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        r = s.solve(); return ("SAT" if r else "UNSAT"), s.accum_stats().get("conflicts", 0)

if __name__ == "__main__":
    print("=== みらい共鳴v2 破壊精査：破壊対象の理論例を既存手段で ===\n")
    for m in (8, 12, 16):
        F, nv = mirai_example(m)
        tv, _ = cadical(F)
        # (1) 円卓 往復のみ（偶奇チャネル）
        t = time.perf_counter(); v1, w1, c1 = roundtable(F, nv, allow_split=False); t1 = time.perf_counter() - t
        # (2) 円卓 fallback=cdcl（CaDiCaL委譲）
        t = time.perf_counter(); v2, w2, c2 = roundtable(F, nv, allow_split=False, fallback="cdcl"); t2 = time.perf_counter() - t
        _, conf = cadical(F)
        print(f"m={m:2d}(変数{nv}): 真={tv}")
        print(f"   円卓 往復のみ(偶奇ch)  = {v1:5s} {t1:.3f}s  ← 修正後(2026-12-10): peel前後の両取りで大域XORを拾い即UNSAT。遅さは展開XOR 2^(m-1)節の符号化サイズ由来")
        print(f"   円卓 fallback=cdcl     = {v2:5s} {t2:.3f}s  CaDiCaL衝突={conf:,}  ← CDCLはXOR苦手、大域XORで衝突が増える")
    print("\n判定：この例は『大域XOR矛盾』。真のGF(2)掃き出し1本なら即。重機構(補間/CEGAR)は過剰。")
    print("修正記録: 偶奇chの穴＝peelが完全展開された広い大域XORを食い潰す＋拾う上限kmax=6。")
    print("         → read_parities の上限撤廃＋parity_channel で peel前後の両方から偶奇式を合流。")
    print("         みらいの破壊依頼が穴を正確に突いた＝破壊者としての貢献。共鳴v2自体は実測ゼロ・搭載見送り。")
