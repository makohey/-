"""作問スクリプト interference_v11_gen.py の点検（ダミーの種だけを使う）。

1. ダミー生成（対照つき）→ 鍵の正解を全列挙（n≤20）か Glucose で独立に照合、SAT の証人を元の式で検査。
2. 問題ファイルに答え・種・枠が入っていないこと。ブロック情報と式の一致（X 行の CNF＝先頭 nX 節、H の番号、共有変数）。
3. 層ごとの件数、重複なし、マニフェストのハッシュの一致。
4. 同じ種なら同じ式が出る（再現性）。中立IDは毎回変わる。
5. 埋まらない枠があると、問題集を書かずに終了コード 2 で止まる。採点用をリポジトリの中に置こうとすると止まる。
6. 計測ハーネス interference_v11.py がそのまま読めて、6腕の確定判定に誤りがない（ダミーなので計測ではなく互換確認）。
7.（r3）通し試験：作問の出力フォルダをそのまま計測版 main() に渡し、判定ログ・証人ログ・マニフェストだけから再集計して照合。
   対照フォルダは別に回す。改ざん・混入・入れ子の出力先への反応。
使い方：python3 tests/test_v11_gen.py
"""
import sys, os, json, glob, subprocess, shutil, hashlib, itertools
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "experiments"))
import interference_v11_gen as G
import interference_v11 as V
from pysat.solvers import Solver

GEN = os.path.join(ROOT, "experiments", "interference_v11_gen.py")
fails = []
def ok(c, m):
    print(("通過 " if c else "失敗 ") + m)
    if not c: fails.append(m)

def gen(out, *extra):
    if os.path.exists(out): shutil.rmtree(out)
    return subprocess.run([sys.executable, GEN, "--dummy", "--problems", f"{out}/problems", "--key", f"{out}/key", *extra],
                          capture_output=True, text=True)

def truth(F, n):
    if n <= 20:
        for m in range(1 << n):
            sol = [(m >> t) & 1 for t in range(n)]
            if G.satisfies(F, sol): return True
        return False
    with Solver(name="glucose4", bootstrap_with=[sorted(c) for c in F]) as s: return s.solve()

# 1〜3
r = gen("/tmp/tg1", "--controls"); ok(r.returncode == 0, "ダミー生成（対照つき）が完走")
keys = [json.loads(l) for l in open("/tmp/tg1/key/key.jsonl")]
main = [k for k in keys if not k.get("control")]; ctrl = [k for k in keys if k.get("control")]
bad = 0; badw = 0; leak = 0; blk = 0; canon = set()
for k in keys:
    d = "/tmp/tg1/problems/controls" if k.get("control") else "/tmp/tg1/problems"
    P = json.load(open(f"{d}/{k['id']}.json")); F = [frozenset(c) for c in P["clauses"]]
    if set(P) != {"id", "n", "clauses", "blocks"} or set(P["blocks"]) != {"X", "H", "shared"}: leak += 1
    if (k["answer"] == "SAT") != truth(F, P["n"]): bad += 1
    if k["answer"] == "SAT" and not G.satisfies(F, [int(b) for b in k["witness"]]): badw += 1
    Xcl = [c for vs, rr in P["blocks"]["X"] for c in G.xor_cnf(tuple(vs), rr)]
    nX = len(Xcl)
    if F[:nX] != Xcl or P["blocks"]["H"] != list(range(nX, len(F))) or P["blocks"]["shared"] != list(range(1, k["k"] + 1)): blk += 1
    if not k.get("control"): canon.add(G.canon(F))
ok(bad == 0, f"鍵の正解を独立に照合（{len(keys)}件、本体 {len(main)}・対照 {len(ctrl)}）：食い違い {bad}")
ok(badw == 0, f"SAT の証人が元の式を満たす：不適合 {badw}")
ok(leak == 0, f"問題ファイルは id・n・clauses・blocks だけ（答え・種・枠なし）：違反 {leak}")
ok(blk == 0, f"ブロック情報と式が一致（X 行の CNF・H の番号・共有変数）：不一致 {blk}")
ok(len(canon) == len(main), f"本体に重複なし（{len(canon)}/{len(main)}）")
cnt = {}
for k in main: cnt[(k["cell"], k["answer"])] = cnt.get((k["cell"], k["answer"]), 0) + 1
ok(len(cnt) == 16 and set(cnt.values()) == {3}, "8枠 × SAT・UNSAT 各3（ダミーの割り当て）")
ok(all(k["answer"] != "ソルバー不一致" for k in ctrl) and {k["k"] for k in ctrl} == {0, 2, 4} and len(ctrl) == 3 * len(main),
   "対照は本体1問ごとに k=0,2,4 の3問、別フォルダ")
for d in ("/tmp/tg1/problems", "/tmp/tg1/problems/controls"):
    m = json.load(open(f"{d}/MANIFEST.json")); h = hashlib.sha256()
    for p in sorted(m["files_sha256"]): h.update(f"{p}:{G.file_sha(os.path.join(d, p))}\n".encode())
    ok(h.hexdigest() == m["problem_set_sha256"] and "answer" not in json.dumps(m), f"マニフェストのハッシュが一致・答えなし（{os.path.basename(d)}）")
s = json.load(open("/tmp/tg1/key/summary.json"))
ok(s["problem_set_sha256"] == json.load(open("/tmp/tg1/problems/MANIFEST.json"))["problem_set_sha256"], "採点用の summary と問題集の全体ハッシュが対応")

# 4. 再現性
gen("/tmp/tg2")
k2 = [json.loads(l) for l in open("/tmp/tg2/key/key.jsonl")]
f1 = {(k["cell"], k["candidate_i"]): G.canon([frozenset(c) for c in json.load(open(f"/tmp/tg1/problems/{k['id']}.json"))["clauses"]]) for k in main}
f2 = {(k["cell"], k["candidate_i"]): G.canon([frozenset(c) for c in json.load(open(f"/tmp/tg2/problems/{k['id']}.json"))["clauses"]]) for k in k2}
ok(f1 == f2, "同じ種なら同じ式（枠・候補番号ごと）")
ok(not ({k["id"] for k in main} & {k["id"] for k in k2}), "中立IDは毎回新しい")
ok(open("/tmp/tg1/key/candidates.jsonl").read() == open("/tmp/tg2/key/candidates.jsonl").read(), "候補の記録（採否・除外理由）も同じ")

# 5. 止まる経路
r = gen("/tmp/tg3", "--dummy-max-cand", "4")
ok(r.returncode == 2 and not glob.glob("/tmp/tg3/problems/*.json") and json.load(open("/tmp/tg3/key/summary.json"))["complete"] is False,
   "候補上限で埋まらないと、問題集を書かずに終了コード 2")
r = subprocess.run([sys.executable, GEN, "--dummy", "--problems", "/tmp/tg4/p", "--key", os.path.join(ROOT, "tmp_key")], capture_output=True, text=True)
ok(r.returncode != 0 and not os.path.exists(os.path.join(ROOT, "tmp_key")), "採点用をリポジトリの中に置こうとすると止まる")
r = subprocess.run([sys.executable, GEN, "--problems", "/tmp/tg5/p", "--key", "/tmp/tg5/k", "--dummy-max-cand", "4"], capture_output=True, text=True)
ok(r.returncode != 0 and not os.path.exists("/tmp/tg5"), "本番では候補上限を変えられない")

# 6. 計測ハーネスとの互換（ダミー）
ans = {k["id"]: k["answer"] for k in main}; bad = 0; n = 0
for p in sorted(glob.glob("/tmp/tg1/problems/q*.json")):
    P = json.load(open(p))
    for arm in V.ARMS:
        rr = V.run_arm(arm, P); n += 1
        for key in ("own", "fb"):
            if rr[key] in V.DECIDED and rr[key] != ans[P["id"]]: bad += 1
ok(bad == 0, f"計測ハーネスがそのまま読める（{n} 件）：確定判定の誤り {bad}")

# 7. 通し試験（r3）：作問の出力フォルダをそのまま計測版の main() に渡し、ログだけから再集計する
HAR = os.path.join(ROOT, "experiments", "interference_v11.py")
def harness(pdir, outdir, *extra):
    if os.path.exists(outdir): shutil.rmtree(outdir)
    return subprocess.run([sys.executable, HAR, pdir, "--runs", "2", "--outdir", outdir, *extra], capture_output=True, text=True)

def reaggregate(pdir, outdir, answers):
    m = json.load(open(f"{outdir}/manifest.json")); inm = json.load(open(f"{pdir}/MANIFEST.json"))
    probs = {json.load(open(os.path.join(pdir, f)))["id"]: json.load(open(os.path.join(pdir, f))) for f in inm["files_sha256"]}
    errs = []
    if m["input_set_sha256"] != inm["problem_set_sha256"]: errs.append("入力セットのハッシュ")
    if m["n_problems"] != len(probs): errs.append("件数")
    for k in ("core.py", "easy.py", "interference.py", "interference_v11.py"):
        if k not in m["version"]: errs.append(f"版に {k} がない")
    for k in ("repo_commit", "python", "python-sat"):
        if not m["environment"].get(k): errs.append(f"環境に {k} がない")
    wrong = 0
    for L in m["logs"]:
        jp, wp = f"{outdir}/{L['judgments']}", f"{outdir}/{L['witnesses']}"
        if G.file_sha(jp) != L["judgments_sha256"] or G.file_sha(wp) != L["witnesses_sha256"]: errs.append("ログのハッシュ")
        J = [json.loads(l) for l in open(jp)]; W = {(w["arm"], w["id"]): w for w in map(json.loads, open(wp))}
        if len(J) != len(V.ARMS) * len(probs) or {(j["arm"], j["id"]) for j in J} != {(a_, i) for a_ in V.ARMS for i in probs}:
            errs.append("判定ログの行がそろっていない")
        tot = {a_: 0.0 for a_ in V.ARMS}
        for j in J:
            tot[j["arm"]] += j["sec"]
            for key, wkey in (("own", "witness_own"), ("with_fallback", "witness_fallback")):
                v = j[key]
                if v in V.DECIDED and v != answers[j["id"]]: wrong += 1
                if v == "SAT":
                    w = W.get((j["arm"], j["id"]))
                    F = [frozenset(c) for c in probs[j["id"]]["clauses"]]
                    if w is None or w[wkey] is None or not G.satisfies(F, [int(b) for b in w[wkey]]): errs.append("SAT に証人がない／満たさない")
        if any(abs(tot[a_] - L["set_total_sec"][a_]) > 1e-6 for a_ in V.ARMS): errs.append("総時間がログと合わない")
    return errs, wrong, m

r = harness("/tmp/tg1/problems", "/tmp/tg1/out", "--diag")
ok(r.returncode == 0, "作問の出力フォルダ（MANIFEST.json・controls 入り）をそのまま main() に渡して完走")
errs, wrong, m = reaggregate("/tmp/tg1/problems", "/tmp/tg1/out", {k["id"]: k["answer"] for k in main})
ok(not errs, f"ログとマニフェストだけから再集計・照合（{m['n_problems']}問×{len(V.ARMS)}腕×{m['runs']}回）：不整合 {sorted(set(errs)) or 'なし'}")
ok(wrong == 0, f"再集計した確定判定の誤り {wrong}")
ok("diag" in m and G.file_sha(f"/tmp/tg1/out/{m['diag']['file']}") == m["diag"]["sha256"], "メモリと部品ログの別走行もマニフェストに記録")
r = harness("/tmp/tg1/problems/controls", "/tmp/tg1/out_c")
errs, wrong, m = reaggregate("/tmp/tg1/problems/controls", "/tmp/tg1/out_c", {k["id"]: k["answer"] for k in ctrl})
ok(r.returncode == 0 and not errs and wrong == 0 and m["n_problems"] == len(ctrl), f"対照フォルダは別に回して別集計（{m['n_problems']}問）")

# 改ざん・混入への反応
shutil.copytree("/tmp/tg1/problems", "/tmp/tg1/tamper"); shutil.rmtree("/tmp/tg1/tamper/controls")
victim = sorted(f for f in os.listdir("/tmp/tg1/tamper") if f.startswith("q"))[0]
P = json.load(open(f"/tmp/tg1/tamper/{victim}")); P["clauses"] = P["clauses"][:-1]; json.dump(P, open(f"/tmp/tg1/tamper/{victim}", "w"))
r = harness("/tmp/tg1/tamper", "/tmp/tg1/out_t")
ok(r.returncode != 0 and "ハッシュ" in (r.stdout + r.stderr), "問題ファイルを書き換えると、計測版は走らずに止まる")
shutil.rmtree("/tmp/tg1/tamper"); shutil.copytree("/tmp/tg1/problems", "/tmp/tg1/tamper"); shutil.rmtree("/tmp/tg1/tamper/controls")
json.dump({"id": "qzz", "n": 1, "clauses": [[1]], "blocks": {"X": [], "H": [], "shared": []}}, open("/tmp/tg1/tamper/qzz.json", "w"))
r = harness("/tmp/tg1/tamper", "/tmp/tg1/out_t")
ok(r.returncode == 0 and "qzz.json" in r.stdout and json.load(open("/tmp/tg1/out_t/manifest.json"))["n_problems"] == len(main),
   "マニフェストに無い .json が混ざっても読まずに知らせる")
r = subprocess.run([sys.executable, GEN, "--dummy", "--problems", "/tmp/tg6/p", "--key", "/tmp/tg6/p/key"], capture_output=True, text=True)
ok(r.returncode != 0 and not os.path.exists("/tmp/tg6"), "採点用を問題集の中に置こうとすると止まる（逆も同じ判定）")

print("\n作問スクリプトの点検：", "全部通過" if not fails else f"{len(fails)} 件失敗")
sys.exit(1 if fails else 0)
