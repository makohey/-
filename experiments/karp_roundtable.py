"""悪魔ちゃんの統合武器「円卓」の実測（ルミ・2026-12-09）
円卓の核心主張（悪魔ちゃん自認）：「強くなるかは往復させると直列より多く決まるか、の実測問題」。
それを直接測る。偶奇でしか出ない固定値(GF(2)掃き出しでge=1、単位伝播では出ない)が、
数え上げの鳩を1羽増やしてUNSATにする混合を作る。偶奇単体でもHall単体でも未決、往復で決まる。

アーム:
  偶奇単体   = engine(['U','F','X'])
  数え上げ単体= engine(['U','F','M'])
  円卓(内蔵往復)= engine(ALL)         … ラボエンジンのprogressループが往復に相当するか
  手往復      = 偶奇で強制変数を抽出→Fに注入→数え上げ … 円卓の往復書簡の最小実装
"""
import sys, itertools
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from pnplab.easy import engine, ALL
from pnplab.core import Cost
from pnplab.methods import peel, read_parities
from knuth_duel import gen_php, satisfies, nvars
from pysat.solvers import Solver

def xor_cnf(vs, rhs):
    out = []
    for bits in itertools.product((0, 1), repeat=len(vs)):
        if sum(bits) % 2 != rhs:
            out.append(tuple(-v if b else v for v, b in zip(vs, bits)))
    return out

def gen_mix_relay(h):
    """PHP(h,h)（充足可能）＋ 存在フラグge付き追加鳩 ＋ 偶奇ブロック(ge=1を大域強制)。
    ge=1なら h+1鳩 h巣でUNSAT。偶奇がge=1を強制するので全体UNSAT。
    ただし ge=1 は GF(2)掃き出しでしか出ない（単位伝播では出ない）。"""
    def p(i, j): return i * h + j + 1          # 既存鳩 i の巣 j
    base = h * h
    def g(j): return base + j + 1               # 追加鳩の巣 j
    ge = base + h + 1
    a, b = base + h + 2, base + h + 3
    F = []
    # PHP(h,h): 各鳩はどこか、各巣は1鳩まで（これだけなら充足可能＝完全マッチング）
    for i in range(h):
        F.append(tuple(p(i, j) for j in range(h)))
    for j in range(h):
        for i1 in range(h):
            for i2 in range(i1 + 1, h):
                F.append((-p(i1, j), -p(i2, j)))
    # 追加鳩g（ge条件付き）
    F.append((-ge,) + tuple(g(j) for j in range(h)))     # ge真→gはどこか
    for j in range(h):
        for i in range(h):
            F.append((-g(j), -p(i, j)))                   # g と既存鳩は同巣不可
        for j2 in range(j + 1, h):
            F.append((-g(j), -g(j2)))                     # gは1巣まで
    # 偶奇ブロック：ge ⊕ a ⊕ b = 1, a ⊕ b = 0 → GF(2)で ge=1（単位伝播では出ない）
    F += xor_cnf([ge, a, b], 1)
    F += xor_cnf([a, b], 0)
    return F

def forced_vars(F):
    """偶奇式をGF(2)掃き出しし、単独変数に強制される値(ge=1 等)を返す。"""
    c = Cost()
    G = peel(set(frozenset(x) for x in F), c)
    eqs = read_parities(G, c)
    piv = {}
    for vs, r in eqs:
        mm = 0
        for v in vs: mm |= (1 << v)
        rr = r
        for pv, (pm, pr) in piv.items():
            if (mm >> pv) & 1: mm ^= pm; rr ^= pr
        if mm == 0: continue
        hb = mm.bit_length() - 1
        for pv in list(piv):
            pm, pr = piv[pv]
            if (pm >> hb) & 1: piv[pv] = (pm ^ mm, pr ^ rr)
        piv[hb] = (mm, rr)
    forced = {}
    for pv, (pm, pr) in piv.items():
        if pm == (1 << pv):
            forced[pv] = pr
    return forced

def run_engine(on, F):
    n = nvars(F); cost = Cost()
    st, why = engine(on)([frozenset(c) for c in F], n, cost)
    return st, cost.total()

def truth(F):
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        return "SAT" if s.solve() else "UNSAT"

if __name__ == "__main__":
    print("=== 円卓の往復効果：偶奇→数え上げが往復で決まるか ===\n")
    for h in (4, 5, 6):
        F = gen_mix_relay(h)
        tv = truth(F)
        xo, _ = run_engine(["U", "F", "X"], F)
        mo, _ = run_engine(["U", "F", "M"], F)
        allo, _ = run_engine(ALL, F)
        # 手往復：偶奇で強制変数抽出 → F に単位注入 → 数え上げ
        fv = forced_vars(F)
        Finj = F + [(v if val else -v,) for v, val in fv.items()]
        ho, _ = run_engine(["U", "F", "M"], Finj)
        print(f"■ 混合リレー h={h}  真={tv}  (強制抽出={ {k:v for k,v in fv.items()} and len(fv)}個)")
        print(f"   偶奇単体={xo}  数え上げ単体={mo}  円卓(内蔵往復)={allo}  手往復(偶奇→注入→数え上げ)={ho}")
    print("\n=== 対照 ===")
    for name, F in [("純PHP(6,5)", gen_php(5)), ("ランダム3-SAT", __import__('knuth_duel').gen_rand3(30, 128, 3))]:
        allo, _ = run_engine(ALL, F)
        print(f"   {name}: 円卓(ALL)={allo}  真={truth(F)}")
