"""interference_v11.py（v1.1-r2）の回帰試験。サタンちゃんの解禁前修正1・2の確認用。

1. 時間切れ試験：締切 0.5 秒にして、各段（MiniSat の準備・探索・証人検査・変換・元の式での検証・切り替え）に
   1 秒の遅延を差し込む。どの段で枠を越えても、確定判定（SAT/UNSAT）を返さず「時間切れ」になること。
2. 本物の重い探索：鳩の巣 12羽11巣を締切 1 秒で D 腕に渡し、MiniSat の探索を締切で止められること（確定を返さない・2 秒以内に戻る）。
3. 既知の小例：自己点検用の6問（本番と重ならない種）を全腕で回し、確定判定が全列挙の正解と一致し、SAT の証人が元の式を満たすこと。
   悪魔ちゃんの B1〜B6（ブロック情報なし）は A・AG・D 腕で同じ確認。
r3 で追加：式の内部形式への変換の段、締切後の事後取り消し（確定・証人不適合とも）、鳩の巣試験の環境依存の扱い。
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
cases = [("parse", "A", probs[0]), ("parse", "D", probs[0]), ("init", "D", probs[0]), ("solve", "D", probs[0]), ("verify", "D", own_sat if truth[own_sat["id"]] else probs[0]),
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

# 2. 本物の重い探索（環境依存を減らす：速い環境で解けてしまったら「試験不成立」として注意に回す。失敗にはしない）
name, F, n, _ = shelf.php(11)
Pphp = {"id": "php11", "n": n, "clauses": [sorted(c) for c in F], "blocks": {"X": [], "H": [], "shared": []}}
t = time.perf_counter(); r = V.run_arm("D", Pphp, budget=1.0); dt = time.perf_counter() - t
if r["fb"] == "UNSAT":
    print(f"注意 鳩の巣12羽11巣が締切1秒内に解けた（{dt:.2f}秒）。この環境では探索停止の試験が成り立たない（ハーネスの欠陥ではない）")
else:
    ok(r["fb"] == "時間切れ" and dt < 2.0, f"鳩の巣12羽11巣・D 腕・締切1秒：{r['fb']}、{dt:.2f}秒（MiniSat の探索を締切で止めた）")
ok(r["fb"] in ("時間切れ", "UNSAT"), "鳩の巣：SAT と言わない")

# 2b. 事後の取り消し（r3）：割り込みと段の確認を無効にして、締切後に判定が出る状況を作る
saved = (V._alarm, V._check, V.satisfies)
try:
    V._alarm = lambda s_, f_: None; V._check = lambda d: None
    V.TEST_DELAY["verify"] = 0.7
    r = V.run_arm("A", own_sat, budget=0.5)
    ok(r["own"] == "時間切れ" and r["fb"] == "時間切れ" and r["wit_own"] is None and r["wit_fb"] is None,
       f"締切後に出た SAT は取り消し：部品だけ={r['own']}、切り替え込み={r['fb']}、{r['sec']:.2f}秒")
    V.satisfies = lambda F_, s_: False                       # 証人を必ず不適合にする模擬
    r = V.run_arm("A", own_sat, budget=0.5)
    ok(r["own"] == "時間切れ" and r["fb"] == "時間切れ" and r["wit_own"] is None,
       f"締切後の「証人不適合」も時間切れにそろえる：部品だけ={r['own']}、{r['sec']:.2f}秒")
    V.TEST_DELAY.clear()
    r = V.run_arm("A", own_sat, budget=30)
    ok(r["own"] == "証人不適合" and r["wit_own"] is not None and r["fb"] == "証人不適合",
       f"締切内の「証人不適合」は未決と区別して証人を残す：部品だけ={r['own']}、切り替え込み={r['fb']}")
finally:
    V._alarm, V._check, V.satisfies = saved; V.TEST_DELAY.clear()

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
