"""実験台の動作確認。python3 demo.py"""
import random
from pnplab import shelf, methods as M, runner, jenga

meth = {"minisat22": M.solver("minisat22"), "cadical153": M.solver("cadical153"),
        "DPLL全部品": M.dpll(), "偶奇（戻す→拾う）": M.parity_method()}

print("■ 1. 小さい棚を全部の案で回す（入れ替え版2通りつき）")
rows = runner.run(meth, shelf.small_shelf(), shuffles=2)
print(runner.report(rows, list(meth), "小さい棚"))

print("\n■ 2. 難しさに触れる：Tseitin（電荷の合計が奇数＝解なし）を大きくしていく")
big = {"minisat22": M.solver("minisat22", conflict_budget=300000), "偶奇（戻す→拾う）": M.parity_method()}
for v in (10, 14, 18, 22, 26, 30, 40):
    p = shelf.tseitin(v, seed=7)
    r = runner.run(big, [p])[0]
    print(f"  {p[0]}（変数{p[2]}・節{len(p[1])}）: minisat 衝突 {r['minisat22']['cost'].get('衝突',0):,}・{r['minisat22']['sec']*1e3:.1f}ms ｜ 偶奇 費用 {r['偶奇（戻す→拾う）']['total']:,}・{r['偶奇（戻す→拾う）']['sec']*1e3:.1f}ms・{r['偶奇（戻す→拾う）']['verdict']}")

print("\n■ 3. 自動ジェンガ：DPLL の部品A〜Jを、ランダム3-SAT（n=20,25、各3問）で外していく")
probs = [shelf.random3(n, 4.26, s) for n in (20, 25) for s in range(3)]
base, res, log = jenga.auto_jenga(lambda on: M.dpll(on, budget=2000), list(M.PARTS), probs, rounds=2)
for line in log: print("  " + line)
for r in res:
    for s in r["steps"]: print("    " + s)
