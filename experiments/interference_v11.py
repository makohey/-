"""MIRAI-INTERFERENCE-01 v1.1 の本計測用ハーネス（実装：ルミ）。サタンちゃんの解禁条件に合わせた版。

入力：作問担当（みらい）が作り、採点担当（サタンちゃん）が渡す問題ファイル。正解は入っていない。
  problems/*.json  1問1ファイル。中身：
    {"id": "中立なID", "n": 変数の数, "clauses": [[リテラル…], …],
     "blocks": {"X": [[[変数…], 右辺], …], "H": [節の番号…], "shared": [共有変数…]}}
  blocks は登録済みのブロック情報（構造既知の族）。腕 B・C だけが使う。腕 A・D は clauses だけを使う。
出力：判定ログ（正解は含まない）。採点はサタンちゃんが鍵と照合して行う。

サタンちゃんの解禁条件への対応
  - 時間：全腕を trace なしで測る。部品の診断ログは別走行（--diag）。
  - 1問・1腕で共通の30秒枠。腕の中で、構造の読み取り・変換・判定・解の復元・元の式での検証まで含める。
    B・C（と A）が未決なら、残り時間で完全ソルバー（MiniSat）へ切り替える。切り替えの時間も同じ枠に入る。
    「部品だけでの確定」と「切り替え込みの確定」を別々に記録する。
  - 計測順を変えて5回以上。腕ごとにセット総時間の中央値を出す。
  - SAT と言うときは、必ず元の式の全節で解を確かめる（正解は使わない）。
"""
import sys, os, json, glob, time, random, signal, hashlib, statistics as st, threading
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pnplab import easy, core
from pnplab.core import satisfies
from pysat.solvers import Solver
import interference as I   # 変換（mix と同じ考え方）と腕 C の部品を使う

BUDGET = 30.0
HERE = os.path.dirname(os.path.abspath(__file__))


def file_hash(p): return hashlib.sha256(open(p, "rb").read()).hexdigest()


VERSION = {"easy.py": file_hash(os.path.join(HERE, "..", "pnplab", "easy.py")),
           "interference.py": file_hash(os.path.join(HERE, "interference.py")),
           "interference_v11.py": file_hash(os.path.abspath(__file__))}


class Timeout(Exception): pass
def _alarm(s, f): raise Timeout
signal.signal(signal.SIGALRM, _alarm)


def with_budget(fn, seconds):
    if seconds <= 0: return ("時間切れ", "枠なし")
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try: return fn()
    except Timeout: return ("時間切れ", "30秒枠")
    finally: signal.setitimer(signal.ITIMER_REAL, 0)


def minisat(F, n, seconds):
    if seconds <= 0: return ("時間切れ", "枠なし")
    with Solver(name="minisat22", bootstrap_with=[sorted(c) for c in F]) as s:
        timer = threading.Timer(seconds, s.interrupt); timer.start()
        r = s.solve_limited(expect_interrupt=True); timer.cancel()
        if r is None: return ("時間切れ", "30秒枠")
        if r:
            m = set(s.get_model()); sol = tuple(1 if v in m else 0 for v in range(1, n + 1))
            return ("SAT", sol) if satisfies(F, sol) else ("未決", "解が元の式を満たさない")
        return ("UNSAT", "minisat")


def transform(P):
    """共有変数 s の H 側の出現を新変数 t に置き換え、(¬s∨t)(s∨¬t) を足す（みらいの変換）"""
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


def run_arm(arm, P):
    """1問・1腕。共通の30秒枠。返り値：(部品だけの判定, 切り替え込みの判定, 秒)"""
    t0 = time.perf_counter(); n = P["n"]; F = [frozenset(c) for c in P["clauses"]]
    left = lambda: BUDGET - (time.perf_counter() - t0)
    G = arm.endswith("G")
    if arm.startswith("D"):
        r = minisat(F, n, left()); return r[0], r[0], time.perf_counter() - t0
    if arm.startswith("A"):
        on = easy.ALL if G else easy.ALL - {"G"}
        r = with_budget(lambda: easy.engine(on)(F, n, core.Cost()), left())
    else:
        d = transform(P)
        if arm.startswith("B"):
            on = easy.ALL if G else easy.ALL - {"G"}
            r = with_budget(lambda: easy.engine(on)(d["F1"], d["n1"], core.Cost()), left())
        else:
            r = with_budget(lambda: I.arm_C(d), left())
        if r[0] == "SAT":                         # 解の復元：t を消して元の式で確かめる
            sol = tuple(r[1][:n]); r = ("SAT", sol) if satisfies(F, sol) else ("未決", "復元した解が元の式を満たさない")
    if r[0] == "SAT" and not satisfies(F, r[1]): r = ("未決", "解が元の式を満たさない")
    own = r[0]
    if own in ("SAT", "UNSAT"): return own, own, time.perf_counter() - t0
    fb = minisat(F, n, left())                    # 未決 → 残り時間で完全ソルバーへ切り替え
    return own, fb[0], time.perf_counter() - t0


ARMS = ["A", "AG", "B", "BG", "C", "D"]


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("problem_dir"); ap.add_argument("--runs", type=int, default=5); ap.add_argument("--seed", type=int, default=20261204)
    ap.add_argument("--out", default=os.path.join(HERE, "v11_log.jsonl")); ap.add_argument("--diag", action="store_true")
    a = ap.parse_args()
    probs = [json.load(open(p)) for p in sorted(glob.glob(os.path.join(a.problem_dir, "*.json")))]
    print("凍結した版：", json.dumps(VERSION, ensure_ascii=False), flush=True)
    print(f"問題 {len(probs)} 問、走行 {a.runs} 回", flush=True)
    out = open(a.out, "w")
    out.write(json.dumps({"version": VERSION, "budget": BUDGET, "runs": a.runs}, ensure_ascii=False) + "\n")
    rng = random.Random(a.seed)
    totals = {arm: [] for arm in ARMS}
    for run in range(a.runs):
        jobs = [(arm, i) for arm in ARMS for i in range(len(probs))]; rng.shuffle(jobs)     # 計測順を毎回変える
        tsum = {arm: 0.0 for arm in ARMS}
        for arm, i in jobs:
            own, fb, sec = run_arm(arm, probs[i]); tsum[arm] += sec
            out.write(json.dumps({"run": run, "arm": arm, "id": probs[i]["id"], "own": own, "with_fallback": fb, "sec": sec}, ensure_ascii=False) + "\n")
        for arm in ARMS: totals[arm].append(tsum[arm])
        print(f"走行 {run+1} 完了：" + "、".join(f"{arm} {tsum[arm]:.2f}秒" for arm in ARMS), flush=True)
    out.write(json.dumps({"set_total_median": {arm: st.median(v) for arm, v in totals.items()}}, ensure_ascii=False) + "\n")
    out.close()
    print("セット総時間の中央値：", {arm: round(st.median(v), 3) for arm, v in totals.items()})
    if a.diag:                                  # 診断は別走行（時間は測らない）
        dout = open(a.out.replace(".jsonl", "_diag.jsonl"), "w")
        for P in probs:
            tr = {"shared": set(P["blocks"]["shared"])}
            easy.engine(easy.ALL - {"G"}, trace=tr)([frozenset(c) for c in P["clauses"]], P["n"], core.Cost())
            tr["shared"] = len(tr["shared"]); dout.write(json.dumps({"id": P["id"], "trace": tr}, ensure_ascii=False) + "\n")
        dout.close()


if __name__ == "__main__":
    main()
