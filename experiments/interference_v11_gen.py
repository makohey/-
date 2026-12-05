"""MIRAI-INTERFERENCE-01 v1.1 の作問専用スクリプト（実装：ルミ／作問条件：みらいの v1.1 事前登録のまま）。

本番は、所長が別のチャット（ルミと別のセッション）で動かす。ルミ（計測担当）はダミーの種でしか動かさない。

作問条件（みらい v1.1 事前登録より。変えない）
  - 8枠：局所サイズ N=40,80 × 共有 k=8,16 × 接続 固定／シャッフル。枠番号 j=4a+2b+c（a=N の添字、b=k の添字、c=接続 0固定 1シャッフル）。
  - 各枠：混合 SAT 30問・混合 UNSAT 30問。両方の局所式が SAT の候補だけを採る（片側だけの矛盾を入れない）。
  - 局所式（旧仕様の3変数 XOR と Horn を維持、密度は v1.1 で固定）：
      XOR 行 floor(0.95N) 本（3変数、重複なし、右辺は 0/1 を等確率、各行を4節の CNF に）
      Horn 三節 2N 本（2負1正、重複なし）、正単位 floor(0.2N) 本・負単位 floor(0.2N) 本（変数は互いに素）
  - 候補 i=0..9999。局所式の乱数 Random(30261204+100000*j+i)、接続シャッフルの乱数 Random(40261204+100000*j+i)。
  - 接続：H 側の変数 1..N を（シャッフル枠ではシャッフルして）先頭 k 個を X 側の 1..k に同一化（旧仕様の mix と同じ）。
  - 正解付け：独立な完全ソルバー（CaDiCaL）で局所 X・局所 H・混合を判定。混合は MiniSat でも判定し、食い違えば除外して記録。
    SAT は証人を元の式の全節で検査。
  - 採用：候補を i の順に見て、正解の層ごとに先着30問（エンジンの成績では選ばない）。
    重複は正規化した節集合（節を並べ替えた形）の一致で除外。番号替えを追加問題として使わない。
  - 1万候補で埋まらない枠があれば、条件は変えず、不足を報告して止める（終了コード 2。問題集は書き出さない）。
  - 対照 k=0,2,4（同じ局所式・同じ接続のやり方）は --controls を付けたときだけ、別フォルダに別の中立IDで作る。本採点の分母には入れない。

出力（2つは必ず別の場所。採点用は共有 GitHub・Notion に置かない）
  問題集  --problems DIR：
    <中立ID>.json  {"id", "n", "clauses", "blocks": {"X": [[[変数…], 右辺]…], "H": [節の番号（0始まり）…], "shared": [共有変数…]}}
    MANIFEST.json  問題の件数、各ファイルの SHA-256、問題集全体の SHA-256、このスクリプトの版。正解・種・採用順・枠は書かない。
    中立ID は暗号用の乱数（secrets）で作るので、ファイル名・並びから答えも枠も分からない。
  採点用  --key DIR：
    key.jsonl         中立IDごと：枠、正解、根拠（使ったソルバーと証人）、生成の種、候補番号、採用順
    candidates.jsonl  全候補の記録：枠、候補番号、局所 X・局所 H・混合の正解、採否と除外理由
    summary.json      枠ごとの候補数・採用数・除外理由の内訳、問題集全体の SHA-256（問題集との対応づけ）

使い方（本番。別チャットで）：
  python3 experiments/interference_v11_gen.py --problems OUT/problems --key OUT/key [--controls]
ダミー（計測担当の動作確認用。本番と重ならない種、小さい枠）：
  python3 experiments/interference_v11_gen.py --dummy --problems /tmp/d/problems --key /tmp/d/key
"""
import sys, os, json, random, secrets, hashlib, argparse, subprocess
from pysat.solvers import Solver

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
SCRIPT_HASH = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()

NS = (40, 80); KS = (8, 16); MODES = ("固定", "シャッフル")
LOCAL_BASE, SHUF_BASE = 30261204, 40261204
DUMMY_LOCAL_BASE, DUMMY_SHUF_BASE = 93261204, 94261204      # ダミー専用。本番の種と重ならない
QUOTA, MAX_CAND = 30, 10000
CONTROL_KS = (0, 2, 4)


def xor_cnf(vs, r):
    """3変数の偶奇 x1⊕x2⊕x3=r を4節の CNF に（旧仕様と同じ：偶奇が合わない割り当てを1つずつ禁止）"""
    out = []
    for m in range(8):
        bits = [(m >> t) & 1 for t in range(len(vs))]
        if sum(bits) % 2 != r:
            out.append(frozenset(v if b == 0 else -v for v, b in zip(vs, bits)))
    return out


def local_formulas(N, rng):
    triples = set(); X = []
    while len(X) < int(0.95 * N):
        t = tuple(sorted(rng.sample(range(1, N + 1), 3)))
        if t in triples: continue
        triples.add(t); X.append((t, rng.randint(0, 1)))
    seen = set(); H = []
    while len(H) < 2 * N:
        a, b, c = rng.sample(range(1, N + 1), 3)
        cl = frozenset({a, -b, -c})              # a が正（2負1正）
        if cl in seen: continue
        seen.add(cl); H.append(cl)
    u = int(0.2 * N)
    vs = rng.sample(range(1, N + 1), 2 * u)
    H += [frozenset({v}) for v in vs[:u]] + [frozenset({-v}) for v in vs[u:]]
    return X, H


def mix(N, k, X, H, shuffle_rng):
    """旧仕様の mix と同じ番号づけ。X は 1..N、H の非共有は N+1..2N-k。shuffle_rng が None なら固定接続"""
    hv = list(range(1, N + 1))
    if shuffle_rng is not None: shuffle_rng.shuffle(hv)
    mp = {h: j + 1 for j, h in enumerate(hv[:k])}
    nxt = N + 1
    for h in range(1, N + 1):
        if h not in mp: mp[h] = nxt; nxt += 1
    Xcl = [c for vs, r in X for c in xor_cnf(vs, r)]
    Hm = [frozenset((1 if l > 0 else -1) * mp[abs(l)] for l in c) for c in H]
    return Xcl + Hm, 2 * N - k, len(Xcl)


def satisfies(F, sol):
    return all(any((l > 0) == bool(sol[abs(l) - 1]) for l in c) for c in F)


def solve(F, n, name):
    with Solver(name=name, bootstrap_with=[sorted(c) for c in F]) as s:
        if s.solve():
            m = set(s.get_model()); sol = tuple(1 if v in m else 0 for v in range(1, n + 1))
            return True, sol
        return False, None


def canon(F): return tuple(sorted(tuple(sorted(c)) for c in F))


def build_cell(j, N, k, mode, lbase, sbase, quota, max_cand, seen, cand_out):
    """1枠ぶん。返り値 (採用リスト, 内訳)"""
    adopted = {True: [], False: []}; stats = {"候補数": 0}
    def bump(key): stats[key] = stats.get(key, 0) + 1
    for i in range(max_cand):
        if len(adopted[True]) >= quota and len(adopted[False]) >= quota: break
        stats["候補数"] += 1
        lseed = lbase + 100000 * j + i; sseed = sbase + 100000 * j + i
        X, H = local_formulas(N, random.Random(lseed))
        rec = {"cell": j, "i": i, "local_seed": lseed, "shuffle_seed": sseed if mode == "シャッフル" else None}
        Xcl = [c for vs, r in X for c in xor_cnf(vs, r)]
        xs, _ = solve(Xcl, N, "cadical153"); hs, _ = solve(H, N, "cadical153")
        rec.update(local_X=xs, local_H=hs)
        if not (xs and hs):
            reason = "局所Xが解なし" if not xs else "局所Hが解なし"
            if not xs and not hs: reason = "局所X・局所Hとも解なし"
            rec["result"] = reason; bump(reason); cand_out.write(json.dumps(rec, ensure_ascii=False) + "\n"); continue
        F, n, nX = mix(N, k, X, H, random.Random(sseed) if mode == "シャッフル" else None)
        t1, w1 = solve(F, n, "cadical153"); t2, w2 = solve(F, n, "minisat22")
        rec["mixed"] = t1
        if t1 != t2:
            rec["result"] = "ソルバー不一致"; bump("ソルバー不一致"); cand_out.write(json.dumps(rec, ensure_ascii=False) + "\n"); continue
        if t1 and not (satisfies(F, w1) and satisfies(F, w2)):
            rec["result"] = "証人が元の式を満たさない"; bump(rec["result"]); cand_out.write(json.dumps(rec, ensure_ascii=False) + "\n"); continue
        key = canon(F)
        if key in seen:
            rec["result"] = "重複"; bump("重複"); cand_out.write(json.dumps(rec, ensure_ascii=False) + "\n"); continue
        if len(adopted[t1]) >= quota:
            rec["result"] = "層が満杯"; bump("層が満杯"); cand_out.write(json.dumps(rec, ensure_ascii=False) + "\n"); continue
        seen.add(key)
        rec["result"] = "採用"; rec["adopt_order"] = len(adopted[t1]); bump("採用")
        cand_out.write(json.dumps(rec, ensure_ascii=False) + "\n")
        adopted[t1].append(dict(rec, F=F, n=n, nX=nX, X=X, H=H, witness=w1, k=k, N=N, mode=mode))
    stats["採用SAT"] = len(adopted[True]); stats["採用UNSAT"] = len(adopted[False])
    return adopted, stats


def problem_json(pid, item):
    k = item["k"]
    return {"id": pid, "n": item["n"], "clauses": [sorted(c) for c in item["F"]],
            "blocks": {"X": [[list(vs), r] for vs, r in item["X"]], "H": list(range(item["nX"], len(item["F"]))),
                       "shared": list(range(1, k + 1))}}


def inside_repo(path):
    p = os.path.realpath(path); r = os.path.realpath(REPO)
    return p == r or p.startswith(r + os.sep)


def file_sha(p): return hashlib.sha256(open(p, "rb").read()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--problems", required=True); ap.add_argument("--key", required=True)
    ap.add_argument("--controls", action="store_true"); ap.add_argument("--dummy", action="store_true")
    ap.add_argument("--dummy-max-cand", type=int, default=None, help="ダミー専用：候補上限を変えて『埋まらなければ止まる』を試す")
    a = ap.parse_args()
    if a.dummy_max_cand is not None and not a.dummy: sys.exit("--dummy-max-cand はダミー専用。本番の条件は変えられない。")
    if inside_repo(a.key):
        sys.exit("採点用の出力先がリポジトリの中にある。共有 GitHub に置かないため、リポジトリの外を指定して。")
    kp, pp = os.path.realpath(a.key), os.path.realpath(a.problems)
    if kp == pp or kp.startswith(pp + os.sep) or pp.startswith(kp + os.sep):
        sys.exit("問題集と採点用は、互いの中に入らない別々の場所にして。")
    for d in (a.problems, a.key):
        if os.path.exists(d) and os.listdir(d): sys.exit(f"{d} が空でない。上書きしないので、空のフォルダを指定して。")
        os.makedirs(d, exist_ok=True)

    if a.dummy:
        lbase, sbase, quota, max_cand, Ns, Ks = DUMMY_LOCAL_BASE, DUMMY_SHUF_BASE, 3, (a.dummy_max_cand or 300), (12, 16), (2, 4)
    else:
        lbase, sbase, quota, max_cand, Ns, Ks = LOCAL_BASE, SHUF_BASE, QUOTA, MAX_CAND, NS, KS
    mode_name = "ダミー" if a.dummy else "本番"
    print(f"{mode_name}：作問スクリプト {SCRIPT_HASH[:12]}…、枠ごと SAT {quota}・UNSAT {quota}、候補上限 {max_cand}", flush=True)

    seen = set(); cells = []; summary = {"mode": mode_name, "script_sha256": SCRIPT_HASH, "cells": []}
    with open(os.path.join(a.key, "candidates.jsonl"), "w") as cand_out:
        for ai, N in enumerate(Ns):
            for bi, k in enumerate(Ks):
                for ci, mode in enumerate(MODES):
                    j = 4 * ai + 2 * bi + ci
                    adopted, stats = build_cell(j, N, k, mode, lbase, sbase, quota, max_cand, seen, cand_out)
                    cells.append((j, adopted)); summary["cells"].append({"cell": j, "N": N, "k": k, "mode": mode, **stats})
                    print(f"枠 {j}（N={N}、k={k}、{mode}）：候補 {stats['候補数']}、採用 SAT {stats['採用SAT']}・UNSAT {stats['採用UNSAT']}", flush=True)
    short = [c for c in summary["cells"] if c["採用SAT"] < quota or c["採用UNSAT"] < quota]
    summary["complete"] = not short
    if short:
        summary["note"] = "埋まらない枠がある。条件は変えず、問題集は書き出さずに止めた。"
        json.dump(summary, open(os.path.join(a.key, "summary.json"), "w"), ensure_ascii=False, indent=1)
        print("埋まらない枠：" + "、".join(f"枠{c['cell']}（SAT {c['採用SAT']}・UNSAT {c['採用UNSAT']}）" for c in short))
        print("条件は変えずに止める。問題集は書き出していない。この表示と summary.json を採点担当へ。")
        sys.exit(2)

    # 中立ID（暗号用の乱数）。並びはIDの文字順なので、答えも枠も表れない
    items = [it for _, ad in cells for t in (True, False) for it in ad[t]]
    ids = set()
    def new_id():
        while True:
            x = "q" + secrets.token_hex(6)
            if x not in ids: ids.add(x); return x
    with open(os.path.join(a.key, "key.jsonl"), "w") as kf:
        for it in items:
            pid = new_id(); P = problem_json(pid, it)
            with open(os.path.join(a.problems, pid + ".json"), "w") as f: json.dump(P, f)
            kf.write(json.dumps({"id": pid, "cell": it["cell"], "N": it["N"], "k": it["k"], "mode": it["mode"],
                                 "answer": "SAT" if it["mixed"] else "UNSAT",
                                 "evidence": ("CaDiCaL と MiniSat が SAT、証人は元の式の全節を満たす" if it["mixed"]
                                              else "CaDiCaL と MiniSat が両方 UNSAT"),
                                 "witness": "".join(map(str, it["witness"])) if it["mixed"] else None,
                                 "local_seed": it["local_seed"], "shuffle_seed": it["shuffle_seed"],
                                 "candidate_i": it["i"], "adopt_order": it["adopt_order"]}, ensure_ascii=False) + "\n")
        if a.controls:                                # 対照（本採点外）。同じ局所式・同じ接続のやり方で k=0,2,4
            cdir = os.path.join(a.problems, "controls"); os.makedirs(cdir, exist_ok=True)
            for it in items:
                for kc in CONTROL_KS:
                    F, n, nX = mix(it["N"], kc, it["X"], it["H"],
                                   random.Random(it["shuffle_seed"]) if it["mode"] == "シャッフル" else None)
                    t, w = solve(F, n, "cadical153"); t2, _ = solve(F, n, "minisat22")
                    pid = new_id(); P = problem_json(pid, dict(it, F=F, n=n, nX=nX, k=kc))
                    with open(os.path.join(cdir, pid + ".json"), "w") as f: json.dump(P, f)
                    kf.write(json.dumps({"id": pid, "control_of_candidate": [it["cell"], it["i"]], "k": kc,
                                         "answer": ("SAT" if t else "UNSAT") if t == t2 else "ソルバー不一致",
                                         "witness": "".join(map(str, w)) if t else None, "control": True},
                                        ensure_ascii=False) + "\n")

    def set_manifest(d):
        files = sorted(p for p in os.listdir(d) if p.endswith(".json") and p != "MANIFEST.json")
        h = hashlib.sha256()
        for p in files: h.update(f"{p}:{file_sha(os.path.join(d, p))}\n".encode())
        m = {"script_sha256": SCRIPT_HASH, "mode": mode_name, "n_problems": len(files),
             "files_sha256": {p: file_sha(os.path.join(d, p)) for p in files}, "problem_set_sha256": h.hexdigest()}
        json.dump(m, open(os.path.join(d, "MANIFEST.json"), "w"), ensure_ascii=False, indent=1)
        return files, h
    if a.controls:
        _, hc = set_manifest(os.path.join(a.problems, "controls")); summary["control_set_sha256"] = hc.hexdigest()
    files, h = set_manifest(a.problems)
    summary["problem_set_sha256"] = h.hexdigest()
    json.dump(summary, open(os.path.join(a.key, "summary.json"), "w"), ensure_ascii=False, indent=1)
    print(f"問題集 {len(files)} 問：{a.problems}（全体 {h.hexdigest()[:12]}…）")
    print(f"採点用：{a.key}（key.jsonl・candidates.jsonl・summary.json）。共有の場所には置かないで。")


if __name__ == "__main__":
    main()
