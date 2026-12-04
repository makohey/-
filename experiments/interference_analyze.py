"""MIRAI-INTERFERENCE-01 の集計（H1・H2・部品別の診断・番号入れ替え対照）"""
import sys, os, json, random, statistics as st
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import interference as I
from pnplab import core

R = [json.loads(l) for l in open(os.path.join(os.path.dirname(__file__), "interference_rows.jsonl"))]
OUT = []
def p(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)

p("# MIRAI-INTERFERENCE-01 実出力（集計）")
p(f"行数 {len(R)}（N×種×k×接続方式）。エンジンのハッシュ {I.ENGINE_HASH}")
wrong = {arm: sum(1 for r in R if r[arm + "_ok"] is False) for arm in ("A", "AG", "B", "BG", "C", "D")}
p("誤判定の数（全行）：", wrong)
to = {arm: sum(1 for r in R if r[arm] == "時間切れ") for arm in ("A", "AG", "B", "BG", "C", "D")}
p("時間切れの数（全行）：", to)

both = [r for r in R if r["locX"] and r["locH"]]
p(f"\n主分母（両局所 SAT）：{len(both)} 行／局所 UNSAT を含む行（別集計）：{len(R)-len(both)} 行")
p("局所のエンジン判定（Gなし）：X 単独の決定率 "
  f"{sum(r['locX_A'] in ('SAT','UNSAT') for r in R)/len(R):.3f}、H 単独 {sum(r['locH_A'] in ('SAT','UNSAT') for r in R)/len(R):.3f}")

p("\n## H1：主干渉率（両局所をエンジンが決定し、混合が未決）。主分母のうち、両局所をエンジン(Gなし)が決定した行で")
p("| N | 接続 | k | 分母 | 混合SAT | A 未決 | 干渉率 | （Gあり）AG 未決 |"); p("| --- | --- | --- | --- | --- | --- | --- | --- |")
for N in sorted({r["N"] for r in R}):
    for mode in ("固定", "シャッフル"):
        for k in (0, 2, 4, 8, 16):
            S = [r for r in both if r["N"] == N and r["mode"] == mode and r["k"] == k
                 and r["locX_A"] in ("SAT", "UNSAT") and r["locH_A"] in ("SAT", "UNSAT")]
            if not S: continue
            und = sum(r["A"] not in ("SAT", "UNSAT") for r in S); undg = sum(r["AG"] not in ("SAT", "UNSAT") for r in S)
            p(f"| {N} | {mode} | {k} | {len(S)} | {sum(r['truth'] for r in S)} | {und} | {und/len(S):.2f} | {undg} |")

p("\n## H2：A の未決を、B（変換＋同じエンジン）と C（変換＋局所専用処理）がどれだけ回復したか（全行、G なし）")
p("| N | k | A 未決 | B で回復 | C で回復 | B と C のどちらか | 決定率 A／B／C／D | 平均秒 A／B／C／D |")
p("| --- | --- | --- | --- | --- | --- | --- | --- |")
dec = lambda v: v in ("SAT", "UNSAT")
for N in sorted({r["N"] for r in R}):
    for k in (0, 2, 4, 8, 16):
        S = [r for r in R if r["N"] == N and r["k"] == k]
        if not S: continue
        U = [r for r in S if not dec(r["A"])]
        rb = sum(dec(r["B"]) for r in U); rc = sum(dec(r["C"]) for r in U); rbc = sum(dec(r["B"]) or dec(r["C"]) for r in U)
        rates = "／".join(f"{sum(dec(r[a]) for r in S)/len(S):.2f}" for a in ("A", "B", "C", "D"))
        secs = "／".join(f"{st.mean(r['t'+a] for r in S):.3f}" for a in ("A", "B", "C", "D"))
        p(f"| {N} | {k} | {len(U)} | {rb} | {rc} | {rbc} | {rates} | {secs} |")
U = [r for r in R if not dec(r["A"])]
if U:
    p(f"\n全体：A の未決 {len(U)} 行のうち、B が決定 {sum(dec(r['B']) for r in U)}（{sum(dec(r['B']) for r in U)/len(U):.1%}）、"
      f"C が決定 {sum(dec(r['C']) for r in U)}（{sum(dec(r['C']) for r in U)/len(U):.1%}）")
p("C の判定の内訳（全行）：", {v: sum(1 for r in R if r["C"] == v) for v in ("SAT", "UNSAT", "未決", "時間切れ")},
  "／C の未決理由：", {w: sum(1 for r in R if r["C"] == "未決" and r["whyC"] == w) for w in {r["whyC"] for r in R if r["C"] == "未決"}})

p("\n## 部品別の診断（A＝元の式、G なし）")
for N in sorted({r["N"] for r in R}):
    S = [r for r in R if r["N"] == N and r["k"] > 0]
    rej = sum(r["traceA"].get("A:確定拒否", 0) for r in S); rejs = sum(r["traceA"].get("A:拒否の残り節に共有変数", 0) for r in S)
    xb = sum(r["traceA"].get("X:候補が満たさない節", 0) for r in S); xbs = sum(r["traceA"].get("X:そのうち共有変数を含む節", 0) for r in S)
    rl = sum(1 for r in S if r["locH_R"] and r["traceA"].get("R:付け替え可", 0) == 0 and r["traceA"].get("呼出:R", 0) > 0)
    frac = st.mean(r["shared_clause_frac"] for r in S)
    p(f"- N={N}（k>0 の {len(S)} 行）：A の確定拒否 {rej} 回、そのうち残り節に共有変数 {rejs} 回（{rejs/max(rej,1):.1%}）。"
      f"共有変数を含む節の割合は平均 {frac:.1%}。")
    p(f"  X の候補が満たさない節 {xb} 本、そのうち共有変数を含む {xbs} 本（{xbs/max(xb,1):.1%}）。"
      f"R が H 単独では使えたのに混合で使えなかった行 {rl}/{len(S)}。")
    k0 = [r for r in R if r["N"] == N and r["k"] == 0]
    p(f"  参考：k=0（つながっていない混合）でも A が未決の行 {sum(not dec(r['A']) for r in k0)}/{len(k0)}")

p("\n## 番号と節順の入れ替え対照（N=40、種0〜9、k=8、固定接続、A のみ、各3通り）")
same = tot = 0
for i in range(10):
    X, H = I.local_formulas(40, i); d = I.mix(40, 8, i, "固定", X, H)
    base = I.eng(d["F0"], d["n0"], False)[0]
    for s in range(3):
        G, _ = core.relabel(d["F0"], d["n0"], random.Random(1000 + 10 * i + s))
        tot += 1; same += (I.eng(G, d["n0"], False)[0] == base)
p(f"元の番号と同じ判定だった割合 {same}/{tot}")
open(os.path.join(os.path.dirname(__file__), "interference_output.txt"), "w").write("\n".join(OUT) + "\n")
