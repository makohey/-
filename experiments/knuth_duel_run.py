"""クヌース決闘・本番ランナー（ルミ・2026-12-07）
アーム A/B/C/D を族ごとに回し、判定・費用・勝敗を表にする。
費用単位: SAT13=mems（決定的, T予算で打切り）, ラボ/再設計=ops（Cost集計）。別建て。壁時計は従。
健全性: SATモデルは必ず元の式で検算。UNSATはガウス0=1/Hall=健全な証明書、小族は全列挙で裏取り。
"""
import sys, time, itertools
sys.path.insert(0, ".")
sys.path.insert(0, "experiments")
from pnplab.easy import engine, ALL
from pnplab.core import Cost
from knuth_duel import (run_sat13, nvars, satisfies, sha, redesign,
                        gen_php, gen_tseitin, gen_rand3, gen_xorsat,
                        gen_tseitin_charge, gen_mix_disjoint)

LAB = engine(ALL)
BUDGET = 200_000_000  # mems

def verify_sat(F, model_dict, n):
    sol = tuple(1 if model_dict.get(v, False) else 0 for v in range(1, n + 1))
    return satisfies(F, sol)

def brute_consistent(F, n, verdict):
    """n<=16 の裏取り（全列挙）。返り: True=一致 / None=スキップ"""
    if n > 16: return None
    sat = any(satisfies(F, bits) for bits in itertools.product((0, 1), repeat=n))
    exp = "SAT" if sat else "UNSAT"
    return (verdict == exp)

def arm_A(F, n):
    r = run_sat13(F, BUDGET)
    ok = True
    if r["verdict"] == "SAT":
        ok = verify_sat(F, r["model"], n)
    return dict(verdict=r["verdict"], cost=r["mems"], wall=r["wall"], unit="mems",
               ok=ok, note=f"nodes={r['nodes']}")

def _lab_on(F, n):
    cost = Cost(); t0 = time.perf_counter()
    F2 = [frozenset(c) for c in F]
    st, why = LAB(F2, n, cost)
    wall = time.perf_counter() - t0
    model = None
    if st == "SAT":
        model = {v: (why[v - 1] == 1) for v in range(1, n + 1)}
    return st, model, cost.total(), wall, why

def arm_B(F, n):
    st, model, ops, wall, why = _lab_on(F, n)
    ok = True if st != "SAT" else verify_sat(F, model, n)
    return dict(verdict=st, cost=ops, wall=wall, unit="ops", ok=ok,
               note=(why if isinstance(why, str) else "model"))

def arm_C(F, n):
    """再設計 + ラボが残余を解く。"""
    cost = Cost(); t0 = time.perf_counter()
    rd = redesign(F, cost)
    if rd["decided"] == "UNSAT":
        wall = time.perf_counter() - t0
        return dict(verdict="UNSAT", cost=cost.total(), wall=wall, unit="ops", ok=True,
                   note="再設計で即決: " + rd["note"])
    res = rd["residual"]; rn = nvars(res) if res else 0
    nn = max(n, rn)
    st, model, ops2, wall2, why = _lab_on(res, nn) if res else ("SAT", {}, 0, 0.0, "空")
    wall = time.perf_counter() - t0
    ops = cost.total() + ops2
    if st == "SAT":
        full = rd["extend"](model or {})
        ok = verify_sat(F, full, n)
        return dict(verdict="SAT", cost=ops, wall=wall, unit="ops", ok=ok, note=rd["note"])
    return dict(verdict=st, cost=ops, wall=wall, unit="ops",
               ok=(st != "SAT"), note=rd["note"] + " | 残余: " + (why if isinstance(why, str) else "model"))

def arm_D(F, n):
    """再設計 + 残余を SAT13 へ引き継ぎ。"""
    cost = Cost(); t0 = time.perf_counter()
    rd = redesign(F, cost)
    redesign_ops = cost.total()
    if rd["decided"] == "UNSAT":
        wall = time.perf_counter() - t0
        return dict(verdict="UNSAT", cost=redesign_ops, wall=wall, unit="ops(再設計のみ)",
                   ok=True, note="再設計で即決: " + rd["note"], sat13_mems=0)
    res = rd["residual"]
    if not res:
        # 純XORがガウスで完全求解。残余なし → extend で全モデルを構成して検算（SAT13不要）。
        full = rd["extend"]({})
        wall = time.perf_counter() - t0
        ok = verify_sat(F, full, n)
        return dict(verdict="SAT", cost=redesign_ops, wall=wall, unit="ops(再設計のみ)",
                   ok=ok, note=rd["note"] + " ｜ ガウス解を直接構成", sat13_mems=0)
    r = run_sat13(res, BUDGET)
    wall = time.perf_counter() - t0
    if r["verdict"] == "SAT":
        full = rd["extend"](r["model"] or {})
        ok = verify_sat(F, full, n)
        return dict(verdict="SAT", cost=redesign_ops, wall=wall, unit="ops+mems",
                   ok=ok, note=rd["note"], sat13_mems=r["mems"])
    return dict(verdict=r["verdict"], cost=redesign_ops, wall=wall, unit="ops+mems",
               ok=(r["verdict"] != "SAT"), note=rd["note"], sat13_mems=r["mems"])

def line(name, F, families_note=""):
    n = nvars(F)
    A = arm_A(F, n); B = arm_B(F, n); C = arm_C(F, n); D = arm_D(F, n)
    bt = brute_consistent(F, n, A["verdict"] if A["verdict"] in ("SAT", "UNSAT") else
                          (B["verdict"] if B["verdict"] in ("SAT", "UNSAT") else "SAT"))
    print(f"\n■ {name}  n={n} 節={len(F)} hash={sha(F)}  {families_note}")
    def fmt(tag, r):
        c = r["cost"]; cs = f"{c:,}" if isinstance(c, int) else str(c)
        extra = ""
        if "sat13_mems" in r and r["sat13_mems"] is not None:
            extra = f" +SAT13 {r['sat13_mems']:,} mems" if r["sat13_mems"] else " (SAT13不要)"
        flag = "" if r["ok"] else "  ★検算NG"
        print(f"   {tag}: {r['verdict']:8s} 費用={cs} {r['unit']}{extra}  壁={r['wall']:.3f}s{flag}")
        if r.get("note"): print(f"         {r['note']}")
    fmt("A SAT13       ", A); fmt("B ラボ従来    ", B)
    fmt("C 再設計+ラボ ", C); fmt("D 再設計+SAT13", D)
    if bt is not None:
        print(f"   [全列挙の裏取り] 判定一致={bt}")
    return A, B, C, D

if __name__ == "__main__":
    print(f"mem予算 T={BUDGET:,}\n" + "=" * 70)
    print("【族1】PHP 鳩の巣 — 解像度の指数下界(Haken 1985)")
    for nn in (8, 10, 12):
        line(f"PHP({nn+1},{nn})", gen_php(nn), "期待: A爆発 / B,C,D=Hall即")
    print("\n" + "=" * 70)
    print("【族2】Tseitin 展開グラフ上の偶奇 — 解像度の指数下界(Urquhart 1987)")
    for k in (80, 120):
        F, _ = gen_tseitin_charge(k, 3, want_sat=False)
        line(f"Tseitin-UNSAT k={k}", F, "期待: A爆発 / B,C,D=GF(2)即")
    for k in (80, 120):
        F, _ = gen_tseitin_charge(k, 3, want_sat=True)
        line(f"Tseitin-SAT k={k}", F, "期待: A苦戦 / C=ガウスで即モデル")
    print("\n" + "=" * 70)
    print("【族3・対照】ランダム3-SAT 相転移 4.267 — 構造なし")
    for seed in (1, 2, 3):
        nn = 150; F = gen_rand3(nn, int(4.267 * nn), seed)
        line(f"rand3 n={nn} seed={seed}", F, "期待: 再設計は無駄骨 / D≒A（上積みなし）")
    print("\n" + "=" * 70)
    print("【族4a】混合SAT(分離): 充足可能Tseitin ∪ 別変数の植込み3-SAT")
    for k in (80, 120):
        F, ne = gen_mix_disjoint(k, 3, n3=120, m3=480)
        line(f"mixSAT k={k} +3SAT(120,480)", F, "期待: 全体SAT。D=偶奇を剥いでSAT13が見る節を圧縮")
    print("\n" + "=" * 70)
    print("【族4b】混合UNSAT(核): UNSAT偶奇核 ∪ 充足可能3-SAT — Dの引き継ぎが決定的")
    import random as _r
    for k in (80, 120):
        ts, ne = gen_tseitin_charge(k, 5, want_sat=False)  # 奇電荷 → 偶奇核でUNSAT
        rng = _r.Random(k * 13 + 1); off = ne
        q = []
        for _ in range(480):   # 別変数の充足可能3-SAT（全体は偶奇核でUNSAT）
            vs = rng.sample(range(off + 1, off + 121), 3)
            q.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
        line(f"mixUNSAT k={k} +3SAT(120,480)", ts + q,
             "期待: A爆発(核を反証不能) / D=偶奇核が0=1で即UNSAT・3-SATに触れない")
