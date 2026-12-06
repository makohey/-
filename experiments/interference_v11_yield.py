"""干渉実験 v1.1 作問版の達成率の確認（調整用。本番の種は使わない）。悪魔ちゃんの達成率実測を、作問コードそのもので追試する。
本番の種系列 30261204/40261204 とも、ダミーの 93261204/94261204 とも重ならない種 95261204/96261204 を使う。各枠 1500 候補。
"""
import sys, os, io, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import interference_v11_gen as G
LB, SB, CAND = 95261204, 96261204, 1500
print("枠 | 候補 | 両局所SAT | 混合SAT | 混合UNSAT | SAT30 に要る候補の目安 | UNSAT30 に要る候補の目安")
for ai, N in enumerate(G.NS):
    for bi, k in enumerate(G.KS):
        for ci, mode in enumerate(G.MODES):
            j = 4 * ai + 2 * bi + ci
            buf = io.StringIO()
            adopted, st = G.build_cell(j, N, k, mode, LB, SB, 10 ** 9, CAND, set(), buf)
            rows = [json.loads(l) for l in buf.getvalue().splitlines()]
            both = [r for r in rows if r.get("local_X") and r.get("local_H")]
            s = sum(1 for r in both if r.get("mixed") is True); u = sum(1 for r in both if r.get("mixed") is False)
            est = lambda c: f"約{int(30 * CAND / c):,}" if c else "1500中0（見込みなし）"
            print(f"j={j} N={N} k={k} {mode} | {len(rows)} | {len(both)}（{len(both)/len(rows):.1%}） | {s}（{s/len(rows):.2%}） | {u}（{u/len(rows):.2%}） | {est(s)} | {est(u)}", flush=True)
