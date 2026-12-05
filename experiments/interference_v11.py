"""MIRAI-INTERFERENCE-01 v1.1 の本計測用ハーネス（実装：ルミ）。版 v1.1-r3。
r2：サタンちゃんの解禁前修正1・2。
r3：悪魔ちゃんの r2 精査の注記とサタンちゃんの接続点検を反映。
  - 入力は問題フォルダの MANIFEST.json に列挙された問題だけを読む。件数・ファイルごと・集合のハッシュを照合し、合わなければ止まる。
  - 式を内部形式に直す処理を時計の内側へ（全腕共通。1問・1腕の30秒枠に入る）。
  - 版の凍結に pnplab/core.py を追加。リポジトリのコミット、Python と python-sat の版もマニフェストへ。
  - 締切を越えたときの扱いをそろえた：確定判定も「証人不適合」も時間切れに落とし、証人は捨てる（未決は未決のまま）。

入力：作問担当が作り、採点担当（サタンちゃん）が渡す問題ファイル。正解は入っていない。
  problems/*.json  1問1ファイル：
    {"id": "中立なID", "n": 変数の数, "clauses": [[リテラル…], …],
     "blocks": {"X": [[[変数…], 右辺], …], "H": [節の番号（0始まり）…], "shared": [共有変数…]}}
  blocks は登録済みのブロック情報（構造既知の族）。腕 B・C だけが使う。腕 A・D は clauses だけを使う。

修正1：30秒を腕全体で守る（r2）
  - 1問・1腕ごとに絶対締切 deadline = 開始時刻 + 30秒 を1つだけ決める。
  - 変換・エンジン・解の復元・元の式での検証・MiniSat の準備（節の投入）・MiniSat の探索・証人検査・切り替え、
    すべてをこの締切の内側で行う。Python 部分は SIGALRM、MiniSat の探索は締切までの残り時間で interrupt。
  - 腕が終わった時点で締切を越えていたら、途中で何が出ていても「時間切れ」にする（確定判定を返さない）。

修正2：凍結ログだけで採点できるようにする（r2）
  - 判定ログ（試行ごとに別ファイル）：id・腕・部品だけの判定・切り替え込みの判定・秒。
  - 証人ログ（試行ごとに別ファイル）：SAT と言ったときの解（元の式で検査済み）。
    元の式を満たさない解は「証人不適合」として、ただの未決と区別する。
  - マニフェスト：版のハッシュ、入力セットのハッシュ、試行ごとの判定ログ・証人ログのハッシュ。
  - 最大メモリと部品ログは、計時とは別の走行（--diag）。1問・1腕ずつ子プロセスで走らせ、os.wait4 で最大常駐量を取る。
"""
import sys, os, json, glob, time, random, signal, hashlib, statistics as st, threading
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pnplab import easy, core
from pnplab.core import satisfies
from pysat.solvers import Solver
import interference as I   # 腕 C の部品を使う

BUDGET = 30.0
HERE = os.path.dirname(os.path.abspath(__file__))
DECIDED = ("SAT", "UNSAT")


def file_hash(p): return hashlib.sha256(open(p, "rb").read()).hexdigest()


VERSION = {"easy.py": file_hash(os.path.join(HERE, "..", "pnplab", "easy.py")),
           "core.py": file_hash(os.path.join(HERE, "..", "pnplab", "core.py")),
           "interference.py": file_hash(os.path.join(HERE, "interference.py")),
           "interference_v11.py": file_hash(os.path.abspath(__file__))}


class Timeout(Exception): pass
def _alarm(s, f): raise Timeout


# 回帰試験のための遅延の差し込み口。本計測では空のまま（何もしない）。
TEST_DELAY = {}
def _delay(stage):
    if stage in TEST_DELAY: time.sleep(TEST_DELAY[stage])


def _check(deadline):
    if time.perf_counter() >= deadline: raise Timeout


def minisat(F, n, deadline):
    """締切の内側で MiniSat。準備（節の投入）も探索も証人検査も締切に入る。"""
    _delay("init")
    s = Solver(name="minisat22", bootstrap_with=[sorted(c) for c in F])
    try:
        _check(deadline)
        timer = threading.Timer(max(0.0, deadline - time.perf_counter()), s.interrupt); timer.start()
        try:
            _delay("solve")
            r = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        _check(deadline)
        if r is None: raise Timeout
        if r:
            m = set(s.get_model()); sol = tuple(1 if v in m else 0 for v in range(1, n + 1))
            _delay("verify")
            ok = satisfies(F, sol); _check(deadline)
            return ("SAT", sol) if ok else ("証人不適合", sol)
        return ("UNSAT", None)
    finally:
        s.delete()


def transform(P):
    """共有変数 s の H 側の出現を新変数 t に置き換え、(¬s∨t)(s∨¬t) を足す（みらいの変換）"""
    _delay("transform")
    n = P["n"]; F = [frozenset(c) for c in P["clauses"]]; Hidx = set(P["blocks"]["H"])
    shared = sorted(P["blocks"]["shared"]); tmap = {s: n + j + 1 for j, s in enumerate(shared)}
    F1 = []; Ht = []
    for i, c in enumerate(F):
        if i in Hidx:
            c2 = frozenset((1 if l > 0 else -1) * tmap.get(abs(l), abs(l)) for l in c); Ht.append(c2); F1.append(c2)
        else: F1.append(c)
    F1 += [frozenset({-s, t}) for s, t in tmap.items()] + [frozenset({s, -t}) for s, t in tmap.items()]
    X = [(tuple(vs), r) for vs, r in P["blocks"]["X"]]
    return dict(F0=F, n0=n, F1=F1, n1=n + len(shared), X=X, Ht=Ht, tmap=tmap)


def _own(arm, P, F, n, deadline):
    """部品だけでの判定。返り値 (判定, 証人)"""
    G = arm.endswith("G"); on = easy.ALL if G else easy.ALL - {"G"}
    if arm.startswith("A"):
        r = easy.engine(on)(F, n, core.Cost())
    else:
        d = transform(P)
        r = easy.engine(on)(d["F1"], d["n1"], core.Cost()) if arm.startswith("B") else I.arm_C(d)
    _check(deadline)
    if r[0] == "SAT":                                 # 解の復元（t を消す）と元の式での検証
        sol = tuple(r[1][:n]); _delay("verify")
        ok = satisfies(F, sol); _check(deadline)
        return ("SAT", sol) if ok else ("証人不適合", sol)
    if r[0] == "UNSAT": return ("UNSAT", None)
    return ("未決", None)


def run_arm(arm, P, budget=None):
    """1問・1腕。絶対締切1つ。返り値 dict(own, fb, sec, wit_own, wit_fb)"""
    budget = BUDGET if budget is None else budget
    n = P["n"]
    out = {"own": "時間切れ", "fb": "時間切れ", "wit_own": None, "wit_fb": None}
    old = signal.signal(signal.SIGALRM, _alarm)
    t0 = time.perf_counter(); deadline = t0 + budget
    signal.setitimer(signal.ITIMER_REAL, budget)
    try:
        _delay("parse")
        F = [frozenset(c) for c in P["clauses"]]       # r3：内部形式への変換も時計の内側
        if arm.startswith("D"):
            r = minisat(F, n, deadline)
            out.update(own=r[0], fb=r[0], wit_own=r[1], wit_fb=r[1])
        else:
            r = _own(arm, P, F, n, deadline)
            out.update(own=r[0], wit_own=r[1])
            if r[0] in DECIDED:
                out.update(fb=r[0], wit_fb=r[1])
            else:                                     # 未決・証人不適合 → 同じ締切の残りで完全ソルバーへ
                _delay("fallback")
                fb = minisat(F, n, deadline)
                out.update(fb=fb[0], wit_fb=fb[1])
    except Timeout:
        pass                                          # 途中まで出た判定は out に残る。未到達の段は「時間切れ」
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)
    out["sec"] = time.perf_counter() - t0
    if out["sec"] > budget:                           # 締切を越えたら確定判定も証人不適合も時間切れ、証人は捨てる
        out.update(own="未決" if out["own"] == "未決" else "時間切れ", fb="時間切れ", wit_own=None, wit_fb=None)
    return out


ARMS = ["A", "AG", "B", "BG", "C", "D"]


def set_hash(files):
    h = hashlib.sha256()
    for p in sorted(files): h.update(f"{os.path.basename(p)}:{file_hash(p)}\n".encode())
    return h.hexdigest()


def bits(sol): return None if sol is None else "".join(map(str, sol))


def diag(probs, outdir):
    """計時と別の走行：最大メモリ（子プロセスごと）と部品ログ。時間は採点に使わない。"""
    rows = []
    for P in probs:
        for arm in ARMS:
            pid = os.fork()
            if pid == 0:
                try: run_arm(arm, P)
                finally: os._exit(0)
            _, status, ru = os.wait4(pid, 0)
            rows.append({"id": P["id"], "arm": arm, "max_rss_kb": ru.ru_maxrss, "exit": status})
        tr = {"shared": set(P["blocks"]["shared"])}
        easy.engine(easy.ALL - {"G"}, trace=tr)([frozenset(c) for c in P["clauses"]], P["n"], core.Cost())
        tr["shared"] = len(tr["shared"])
        rows.append({"id": P["id"], "arm": "A-trace", "trace": tr})
    p = os.path.join(outdir, "diag.jsonl")
    with open(p, "w") as f:
        for r in rows: f.write(json.dumps(r, ensure_ascii=False) + "\n")
    return p


def load_set(problem_dir):
    """MANIFEST.json に列挙された問題だけを読む。件数・ファイルごと・集合のハッシュを照合する"""
    mp = os.path.join(problem_dir, "MANIFEST.json")
    if not os.path.exists(mp): sys.exit(f"{mp} がない。作問スクリプトの出力フォルダを渡して。")
    m = json.load(open(mp)); listed = sorted(m["files_sha256"])
    files = [os.path.join(problem_dir, p) for p in listed]
    for p in files:
        if not os.path.exists(p): sys.exit(f"マニフェストにある {os.path.basename(p)} が見つからない。")
        if file_hash(p) != m["files_sha256"][os.path.basename(p)]: sys.exit(f"{os.path.basename(p)} のハッシュがマニフェストと合わない。")
    if len(files) != m["n_problems"]: sys.exit("件数がマニフェストと合わない。")
    if set_hash(files) != m["problem_set_sha256"]: sys.exit("問題集全体のハッシュがマニフェストと合わない。")
    extra = sorted(p for p in os.listdir(problem_dir) if p.endswith(".json") and p != "MANIFEST.json" and p not in m["files_sha256"])
    probs = [json.load(open(p)) for p in files]
    for P in probs:
        if set(P) != {"id", "n", "clauses", "blocks"}: sys.exit(f"{P.get('id')} に想定外の項目がある（答えなどが混ざっていないか確認して）。")
    return files, probs, m, extra


def environment():
    import platform, subprocess
    try: commit = subprocess.run(["git", "-C", HERE, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    except Exception: commit = None
    try:
        dirty = subprocess.run(["git", "-C", HERE, "status", "--porcelain", "--", "experiments/interference_v11.py", "experiments/interference.py", "pnplab"],
                               capture_output=True, text=True).stdout.strip() != ""
    except Exception: dirty = None
    try:
        from importlib.metadata import version; pysat_v = version("python-sat")
    except Exception: pysat_v = None
    return {"repo_commit": commit, "repo_dirty_measured_files": dirty, "python": platform.python_version(), "python-sat": pysat_v}


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("problem_dir"); ap.add_argument("--runs", type=int, default=5); ap.add_argument("--seed", type=int, default=20261204)
    ap.add_argument("--outdir", default=os.path.join(HERE, "v11_out")); ap.add_argument("--diag", action="store_true")
    a = ap.parse_args()
    files, probs, inman, extra = load_set(a.problem_dir)
    if extra: print("注意：マニフェストに無い .json は読まない：", "、".join(extra), flush=True)
    os.makedirs(a.outdir, exist_ok=True)
    manifest = {"version": VERSION, "environment": environment(), "budget": BUDGET, "runs": a.runs, "order_seed": a.seed,
                "input_set_sha256": set_hash(files), "input_manifest_sha256": file_hash(os.path.join(a.problem_dir, "MANIFEST.json")),
                "n_problems": len(probs), "logs": []}
    print("凍結した版：", json.dumps(VERSION, ensure_ascii=False), flush=True)
    print(f"問題 {len(probs)} 問（入力セット {manifest['input_set_sha256'][:12]}…）、走行 {a.runs} 回", flush=True)
    rng = random.Random(a.seed); totals = {arm: [] for arm in ARMS}
    for run in range(a.runs):
        jobs = [(arm, i) for arm in ARMS for i in range(len(probs))]; rng.shuffle(jobs)   # 計測順を毎回変える
        tsum = {arm: 0.0 for arm in ARMS}
        lp = os.path.join(a.outdir, f"run{run}_judgments.jsonl"); wp = os.path.join(a.outdir, f"run{run}_witnesses.jsonl")
        with open(lp, "w") as lf, open(wp, "w") as wf:
            for arm, i in jobs:
                P = probs[i]; r = run_arm(arm, P); tsum[arm] += r["sec"]
                lf.write(json.dumps({"run": run, "arm": arm, "id": P["id"], "own": r["own"], "with_fallback": r["fb"], "sec": r["sec"]}, ensure_ascii=False) + "\n")
                if r["wit_own"] is not None or r["wit_fb"] is not None:
                    wf.write(json.dumps({"run": run, "arm": arm, "id": P["id"], "own": r["own"], "witness_own": bits(r["wit_own"]),
                                         "with_fallback": r["fb"], "witness_fallback": bits(r["wit_fb"])}, ensure_ascii=False) + "\n")
        manifest["logs"].append({"run": run, "judgments": os.path.basename(lp), "judgments_sha256": file_hash(lp),
                                 "witnesses": os.path.basename(wp), "witnesses_sha256": file_hash(wp), "set_total_sec": tsum})
        for arm in ARMS: totals[arm].append(tsum[arm])
        print(f"走行 {run+1} 完了：" + "、".join(f"{arm} {tsum[arm]:.2f}秒" for arm in ARMS), flush=True)
    manifest["set_total_median_sec"] = {arm: st.median(v) for arm, v in totals.items()}
    if a.diag:
        dp = diag(probs, a.outdir); manifest["diag"] = {"file": os.path.basename(dp), "sha256": file_hash(dp)}
    with open(os.path.join(a.outdir, "manifest.json"), "w") as f: json.dump(manifest, f, ensure_ascii=False, indent=1)
    print("セット総時間の中央値：", {arm: round(v, 3) for arm, v in manifest["set_total_median_sec"].items()})
    print("マニフェスト：", os.path.join(a.outdir, "manifest.json"))


if __name__ == "__main__":
    main()
