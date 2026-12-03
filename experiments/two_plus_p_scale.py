"""(2+p)-SAT で n を大きくしたとき、簡単さエンジン（後戻りなし）がどこで止まるか。各10問、種0〜9。"""
import sys, os, time, statistics as st
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from pnplab import easy, shelf, core
from pnplab.runner import run_one
RATIO = {0.4: 1.67, 0.6: 2.3, 0.8: 3.2, 1.0: 4.26}
print("| p | 密度 | n | 解あり | 決定（解あり/解なし） | 未決 | 誤り | 平均費用 | 平均秒 |"); print("| --- | --- | --- | --- | --- | --- | --- | --- | --- |")
for p in (0.4, 0.6, 0.8, 1.0):
    for n in (80, 160):
        rs = []
        for s in range(10):
            name, F, nn, _ = shelf.two_plus_p(n, RATIO[p], p, s); ans = core.truth(F, nn)
            rs.append((ans, run_one(easy.engine(), F, nn, ans)))
        ds = sum(r["verdict"] == "SAT" for _, r in rs); du = sum(r["verdict"] == "UNSAT" for _, r in rs)
        print(f"| {p} | {RATIO[p]} | {n} | {sum(a for a,_ in rs)} | {ds}/{du} | {sum(r['verdict']=='未決' for _,r in rs)} | {sum(r['wrong'] for _,r in rs)} | {st.mean(r['total'] for _,r in rs):,.0f} | {st.mean(r['sec'] for _,r in rs):.2f} |", flush=True)
