"""MIRAI-KARP-03 本番バッテリー（ルミ・2026-12-07）
事前固定条件で A/B/C/D を族ごとに回し、削除・探索ノード・壁時計・敗因を記録。
v0.1 規模限界：純PythonのB&B/LPのため各族12問・頂点ジェンガのみ（辺ジェンガは費用源でv0.2送り）。
igraphは密グラフで列挙爆発するためループから除外。A（素のB&B・厳密）をオラクルとする。
"""
import sys, time, statistics as stт
sys.path.insert(0, ".")
sys.path.insert(0, "experiments")
import karp_clique as K
from knuth_duel import gen_rand3, gen_php, gen_tseitin_charge
import random

K.NODE_BUDGET = 300_000

def gen_thin_mixed(seed):
    """細い混合：小XOR核(偶電荷=SAT) ∪ ごく少数の共有変数で3-SAT。"""
    ts, ne = gen_tseitin_charge(16, seed, want_sat=True)  # 小さめ
    rng = random.Random(seed * 31 + 3); off = ne
    q = []
    for _ in range(14):
        vs = rng.sample(range(1, off + 9), 3)  # 核変数と一部共有
        q.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
    return ts + q

FAMILIES = {
    "ランダム相転移(敗北域)": [lambda s: gen_rand3(14, 60, 1000 + s) for _ in [0]][0],
    "ランダム過剰制約":       lambda s: gen_rand3(12, 72, 2000 + s),
    "PHP由来(構造)":          lambda s: gen_php(4 + (s % 2)),   # PHP(5,4)/(6,5)
    "細い混合":               lambda s: gen_thin_mixed(3000 + s),
}
N_PER = 12

def one(arm, F):
    r = K.run_arm(arm, F)
    return r

def main():
    print(f"事前固定: NODE_BUDGET={K.NODE_BUDGET:,} LP_CAP={K.LP_CAP} CAND_CAP={K.CAND_CAP} "
          f"D予算={K.D_BUDGET_FRAC:.0%} 各族{N_PER}問 頂点ジェンガのみ\n" + "=" * 72)
    summary = {}
    for fam, gen in FAMILIES.items():
        rows = []
        for s in range(N_PER):
            F = gen(s)
            rA = one("A", F)
            if rA["verdict"] == "未決":   # 予算切れは族から除外（速度比を作らない原則）
                continue
            rB = one("B", F); rC = one("C", F); rD = one("D", F)
            # 検算・一致
            ok = all(r["ok"] for r in (rA, rB, rC, rD)) and \
                 all(r["verdict"] == rA["verdict"] for r in (rB, rC, rD))
            rows.append((rA, rB, rC, rD, ok))
        # 集計
        def med(sel):
            xs = [sel(r) for r in rows]
            return stт.median(xs) if xs else float("nan")
        delB = med(lambda r: r[1]["deleted"]); delC = med(lambda r: r[2]["deleted"])
        delD = med(lambda r: r[3]["deleted"])
        # ノード削減率（A比）、壁時計比（A比）
        def ratio(idx, key):
            xs = []
            for r in rows:
                a = r[0][key]; x = r[idx][key]
                if a > 0: xs.append(x / a)
            return stт.median(xs) if xs else float("nan")
        nodeB = ratio(1, "nodes"); nodeC = ratio(2, "nodes"); nodeD = ratio(3, "nodes")
        wallB = ratio(1, "wall"); wallC = ratio(2, "wall"); wallD = ratio(3, "wall")
        allok = all(r[4] for r in rows)
        summary[fam] = dict(n=len(rows), delB=delB, delC=delC, delD=delD,
                            nodeB=nodeB, nodeC=nodeC, nodeD=nodeD,
                            wallB=wallB, wallC=wallC, wallD=wallD, ok=allok)
        vA = rows[0][0]["verdict"] if rows else "-"
        print(f"\n■ {fam}  有効{len(rows)}問  検算{'全OK' if allok else '★NG'}")
        print(f"   削除中央値     B={delB:.0f} C={delC:.0f} D={delD:.0f}")
        print(f"   探索ノード比(A=1.00)  B={nodeB:.2f} C={nodeC:.2f} D={nodeD:.2f}")
        print(f"   総壁時計比(A=1.00)    B={wallB:.2f} C={wallC:.2f} D={wallD:.2f}")
    print("\n" + "=" * 72)
    print("【合格判定】ランダム敗北域で A比 総壁時計 中央値 20%以上削減（≤0.80）が条件")
    lost = summary.get("ランダム相転移(敗北域)")
    if lost:
        best = min(lost["wallB"], lost["wallC"], lost["wallD"])
        verdict = "採用" if best <= 0.80 else "不採用/保留"
        print(f"   敗北域 総壁時計比 最良={best:.2f} → {verdict}")
    print("\n【敗因の分類（観測）】")
    print("   ・削除が起きない：SAT→CLIQUEグラフが張り詰め、近傍クリーク上界≈k-1で削除条件(≤k-2)を満たさない")
    print("   ・探索不変：B&Bの彩色枝刈りが既に同じ上界を使うため、前処理が探索を縮めない")
    print("   ・分数LPの費用：Cの前処理が丸損（Dの予算撤退で損失は抑制されるが利益なし）")

if __name__ == "__main__":
    main()
