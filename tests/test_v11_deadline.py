"""interference_v11.py（v1.1-r2）の回帰試験。サタンちゃんの解禁前修正1・2の確認用。

1. 時間切れ試験：締切 0.5 秒にして、各段（MiniSat の準備・探索・証人検査・変換・元の式での検証・切り替え）に
   1 秒の遅延を差し込む。どの段で枠を越えても、確定判定（SAT/UNSAT）を返さず「時間切れ」になること。
2. 本物の重い探索：鳩の巣 12羽11巣を締切 1 秒で D 腕に渡し、MiniSat の探索を締切で止められること（確定を返さない・2 秒以内に戻る）。
3. 既知の小例：自己点検用の6問（本番と重ならない種）を全腕で回し、確定判定が全列挙の正解と一致し、SAT の証人が元の式を満たすこと。
   悪魔ちゃんの B1〜B6（ブロック情報なし）は A・AG・D 腕で同じ確認。
使い方：python3 tests/test_v11_deadline.py <自己点検用の問題フォルダ>
"""
import sys, os, json, glob, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "experiments"))
import interference_v11 as V
from pnplab import core, shelf

fails = []
def ok(cond, msg):
    print(("通過 " if cond else "失敗 ") + msg)
    if not cond: fails.append(msg)

probs = [json.load(open(p)) for p in sorted(glob.glob(os.path.join(sys.argv[1], "*.json")))]
truth = {P["id"]: core.truth([frozenset(c) for c in P["clauses"]], P["n"]) for P in probs}

# 試験に使う問題を選ぶ：部品だけで SAT と言える問題（A 腕）と、A 腕が未決になる問題（切り替えが走る）
own_sat = next((P for P in probs if V.run_arm("A", P)["own"] == "SAT"), None)
undecided = next((P for P in probs if V.run_arm("A", P)["own"] == "未決"), None)
if undecided is None:   # 自己点検問題に無ければ、A 腕が未決になる既知問題 B4（悪魔ちゃん作・回帰用）を使う
    _, F4, n4, _ = shelf.load_dimacs(os.path.join(ROOT, "adversary", "round_b", "B4.cnf"))
    undecided = {"id": "B4", "n": n4, "clauses": [sorted(c) for c in F4], "blocks": {"X": [], "H": [], "shared": []}}
ok(V.run_arm("A", undecided)["own"] == "未決", f"A 腕が未決になる試験問題（{undecided['id']}）がある")
ok(own_sat is not None, "部品だけで SAT になる試験問題がある")

# 1. 時間切れ試験
cases = [("init", "D", probs[0]), ("solve", "D", probs[0]), ("verify", "D", own_sat if truth[own_sat["id"]] else probs[0]),
         ("verify", "A", own_sat), ("transform", "B", probs[0]), ("transform", "C", probs[0])]
cases += [("fallback", "A", undecided), ("init", "A", undecided), ("solve", "A", undecided)]
# 切り替え先が SAT を出す場合の証人検査：A 腕（G なし）が未決で解ありの B5（回帰用）
_, F5, n5, _ = shelf.load_dimacs(os.path.join(ROOT, "adversary", "round_b", "B5.cnf"))
B5 = {"id": "B5", "n": n5, "clauses": [sorted(c) for c in F5], "blocks": {"X": [], "H": [], "shared": []}}
r5 = V.run_arm("A", B5); ok(r5["own"] == "未決" and r5["fb"] == "SAT", f"B5：A 腕は部品だけ={r5['own']}、切り替え込み={r5['fb']}")
cases += [("verify", "A", B5)]
for stage, arm, P in cases:
    V.TEST_DELAY.clear(); V.TEST_DELAY[stage] = 1.0
    t = time.perf_counter(); r = V.run_arm(arm, P, budget=0.5); dt = time.perf_counter() - t
    V.TEST_DELAY.clear()
    ok(r["fb"] == "時間切れ" and r["fb"] not in V.DECIDED and r["wit_fb"] is None and dt < 1.0,
       f"段「{stage}」腕 {arm}：切り替え込み={r['fb']}、部品だけ={r['own']}、{dt:.2f}秒")

# 2. 本物の重い探索
name, F, n, _ = shelf.php(11)
Pphp = {"id": "php11", "n": n, "clauses": [sorted(c) for c in F], "blocks": {"X": [], "H": [], "shared": []}}
t = time.perf_counter(); r = V.run_arm("D", Pphp, budget=1.0); dt = time.perf_counter() - t
ok(r["fb"] == "時間切れ" and dt < 2.0, f"鳩の巣12羽11巣・D 腕・締切1秒：{r['fb']}、{dt:.2f}秒（MiniSat の探索を締切で止めた）")

# 3. 既知の小例で正しさ
bad = 0; cnt = 0
for P in probs:
    F = [frozenset(c) for c in P["clauses"]]
    for arm in V.ARMS:
        r = V.run_arm(arm, P); cnt += 1
        for k, w in (("own", "wit_own"), ("fb", "wit_fb")):
            if r[k] in V.DECIDED and (r[k] == "SAT") != truth[P["id"]]: bad += 1
            if r[k] == "SAT" and not core.satisfies(F, r[w]): bad += 1
ok(bad == 0, f"自己点検6問×6腕={cnt}件：誤判定・不適合証人 {bad}")
bad = 0
ans = {"B1": True, "B2": False, "B3": False, "B4": False, "B5": True, "B6": True}   # 公開済みの答え（回帰用）
for p in sorted(glob.glob(os.path.join(ROOT, "adversary", "round_b", "B*.cnf"))):
    _, F, n, _ = shelf.load_dimacs(p); key = os.path.basename(p)[:2]
    P = {"id": key, "n": n, "clauses": [sorted(c) for c in F], "blocks": {"X": [], "H": [], "shared": []}}
    for arm in ("A", "AG", "D"):
        r = V.run_arm(arm, P)
        for k in ("own", "fb"):
            if r[k] in V.DECIDED and (r[k] == "SAT") != ans[key]: bad += 1
ok(bad == 0, f"B1〜B6 × A・AG・D：誤判定 {bad}")

print("\n回帰試験：", "全部通過" if not fails else f"{len(fails)} 件失敗")
sys.exit(1 if fails else 0)
