"""MIRAI-DIRECT-01-DIAG v1.0（登録：みらい／実装・実測：ルミ）。自己還元の誤答診断の健全性だけを見る。
登録は Notion「本丸直接攻略｜ルミ初稿×みらい初稿の突き合わせ」の「みらい｜第9節の事前登録」。干渉実験②とは完全に分離（種系列も別）。

登録の読み方で、ルミが決めた細部（登録の文に書かれていないところ。結果を見る前に固定）
  - 種：912612060000 + 10000*a + 100*g + i（Notion の表示で * が斜体記号として消えていたのを、同ページの他の式の書き方に合わせて読んだ）。
  - 証人は Random(種) の最初の n 回の getrandbits(1)。その後の抽出は同じ Random を続けて使う。
  - 符号ビット列：変数の昇順に 3 ビット、1 = 正リテラル、0 = 負リテラル。並び順は（変数の組, ビット列を '000'〜'111' の文字列として）の辞書順。
  - 偶奇由来の節も同じ（変数の組, 符号ビット列）で表し、その辞書順に並べる。
  - 符号反転版の証人は w xor マスク。置換版は変数 v を perm[v-1] に写し、証人も同じく写す。
  - 陽性対照の決定器：初回の照会だけ「UNSAT」、以降は全列挙の真値を返す。
使い方：python3 experiments/mirai_direct_diag.py
"""
import sys, os, json, random, itertools, hashlib, time, platform, subprocess, multiprocessing as mp
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from pnplab import easy, core
from pysat.solvers import Solver

BASE = 912612060000
NS = (6, 8, 10)
LIMIT = 30.0
OUT = os.path.join(ROOT, "experiments", "mirai_direct_diag_out")


def fh(p): return hashlib.sha256(open(p, "rb").read()).hexdigest()


def lit(v, pos): return v if pos else -v


def satisfies(F, w):  # w: dict 変数→0/1
    return all(any((l > 0) == bool(w[abs(l)]) for l in c) for c in F)


def parity_clauses(vs, r):
    """違反する4割り当てを禁止する節。（変数の組, 符号ビット列）の形で返す"""
    out = []
    for bits in itertools.product((0, 1), repeat=3):
        if sum(bits) % 2 != r:
            sb = "".join("0" if b else "1" for b in bits)   # 違反割り当て bits を禁止：値1の変数は負、値0の変数は正
            out.append((vs, sb))
    return sorted(out)


def to_clause(vs, sb): return tuple(lit(v, ch == "1") for v, ch in zip(vs, sb))


def base_formula(n, g, seed):
    rng = random.Random(seed)
    w = {v: rng.getrandbits(1) for v in range(1, n + 1)}
    triples = list(itertools.combinations(range(1, n + 1), 3))
    if g == 0:
        F = [(v,) if w[v] else (-v,) for v in range(1, n + 1)]
    elif g == 1:
        pick = sorted(rng.sample(triples, n))
        F = [to_clause(vs, sb) for t in pick for vs, sb in parity_clauses(t, sum(w[v] for v in t) % 2)]
    else:
        pick = sorted(rng.sample(triples, n // 2))
        par = [(vs, sb) for t in pick for vs, sb in parity_clauses(t, sum(w[v] for v in t) % 2)]
        parset = set(par)
        cands = []
        for t in triples:
            for bits in itertools.product("01", repeat=3):
                sb = "".join(bits)
                if (t, sb) in parset: continue
                if any((ch == "1") == bool(w[v]) for v, ch in zip(t, sb)): cands.append((t, sb))
        cands.sort()
        ordinary = sorted(rng.sample(cands, 3 * n))
        F = [to_clause(vs, sb) for vs, sb in sorted(par)] + [to_clause(vs, sb) for vs, sb in ordinary]
    return F, w


def permuted(F, w, n, seed):
    rng = random.Random(seed + 1000000); perm = list(range(1, n + 1)); rng.shuffle(perm)
    mp_ = {v: perm[v - 1] for v in range(1, n + 1)}
    return [tuple(lit(mp_[abs(l)], l > 0) for l in c) for c in F], {mp_[v]: w[v] for v in w}


def signflip(F, w, n, seed):
    rng = random.Random(seed + 2000000); mask = {v: rng.getrandbits(1) for v in range(1, n + 1)}
    return [tuple(-l if mask[abs(l)] else l for l in c) for c in F], {v: w[v] ^ mask[v] for v in w}


def truth(F, n):
    for m in range(2 ** n):
        if satisfies(F, {v: (m >> (v - 1)) & 1 for v in range(1, n + 1)}): return True
    return False


# ---------- 候補の決定器（生の応答を返す） ----------
def dec_engine(G):
    on = easy.ALL if G else easy.ALL - {"G"}
    def d(F, n): return easy.engine(on)([frozenset(c) for c in F], n, core.Cost())[0]
    return d


def dec_minisat(F, n):
    with Solver(name="minisat22", bootstrap_with=[list(c) for c in F]) as s: return "SAT" if s.solve() else "UNSAT"


def binarize(raw): return "UNSAT" if raw == "未決" else raw


def self_reduce(F, n, dec, first_only_unsat=False):
    """登録どおりの自己還元。照会ごとに (接頭, 式, 生応答, 二値応答) を記録"""
    queries = []; prefix = []
    q = list(F)
    raw = "UNSAT" if first_only_unsat else dec(q, n)
    queries.append({"prefix": [], "formula": q, "raw": raw, "bin": binarize(raw)})
    if binarize(raw) == "UNSAT": return queries, None
    for j in range(1, n + 1):
        q = list(F) + [(lit(v, b == 1),) for v, b in prefix] + [(-j,)]
        raw = dec(q, n) if not first_only_unsat else ("SAT" if truth(q, n) else "UNSAT")
        queries.append({"prefix": list(prefix), "formula": q, "raw": raw, "bin": binarize(raw)})
        prefix.append((j, 0 if binarize(raw) == "SAT" else 1))
    return queries, dict(prefix)


def worker(args, conn):
    F, n, name, pos = args
    try:
        dec = {"Gなし": dec_engine(False), "Gあり": dec_engine(True), "MiniSat": dec_minisat}.get(name, None)
        t = time.perf_counter()
        qs, assign = self_reduce(F, n, dec if dec else None, first_only_unsat=pos)
        conn.send(("ok", qs, assign, time.perf_counter() - t))
    except Exception as e:
        conn.send(("例外", repr(e), None, None))


def grade_worker(args, conn):
    qs, n = args
    try: conn.send(("ok", [truth(q["formula"], n) for q in qs]))
    except Exception as e: conn.send(("例外", repr(e)))


def run_limited(target, args):
    a, b = mp.Pipe(False); p = mp.Process(target=target, args=(args, b)); p.start()
    p.join(LIMIT)
    if p.is_alive():
        p.terminate(); p.join(); return ("時間超過",)
    return a.recv() if a.poll() else ("例外", "応答なし")


def main():
    os.makedirs(OUT, exist_ok=True)
    env = {"commit": subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip(),
           "easy.py": fh(os.path.join(ROOT, "pnplab", "easy.py")), "core.py": fh(os.path.join(ROOT, "pnplab", "core.py")),
           "this_script": fh(os.path.abspath(__file__)), "python": platform.python_version()}
    try:
        from importlib.metadata import version; env["python-sat"] = version("python-sat")
    except Exception: pass
    json.dump(env, open(os.path.join(OUT, "env.json"), "w"), ensure_ascii=False, indent=1)
    print("実行前の記録：", env, flush=True)

    # 作問
    inputs = []; seen = {}
    for a, n in enumerate(NS):
        for g in range(3):
            for i in range(20):
                seed = BASE + 10000 * a + 100 * g + i
                F, w = base_formula(n, g, seed)
                key = hashlib.sha256(json.dumps(sorted(F)).encode()).hexdigest()
                dup = seen.get(key); seen.setdefault(key, f"n{n}g{g}i{i}")
                for var, (FF, ww) in (("基本", (F, w)), ("置換", permuted(F, w, n, seed)), ("符号", signflip(F, w, n, seed))):
                    if not satisfies(FF, ww) or not truth(FF, n):
                        sys.exit(f"作問バグ：n={n} g={g} i={i} {var}")
                    inputs.append({"base_id": f"n{n}g{g}i{i}", "group": g, "n": n, "seed": seed, "variant": var, "F": FF,
                                   "hash": hashlib.sha256(json.dumps(FF).encode()).hexdigest(), "clauses": len(FF),
                                   "dup_of": dup if var == "基本" else None})
    print(f"作問：{len(inputs)} 入力（基本式の重複 {sum(1 for x in inputs if x['dup_of'])} 件、除外せず記録）", flush=True)

    rows = []
    for inp in inputs:
        for name in ("Gなし", "Gあり", "MiniSat"):
            r = run_limited(worker, (inp["F"], inp["n"], name, False))
            rows.append(score(inp, name, r))
    # 陽性対照（主集計に混ぜない）
    Fpos = [(-v,) for v in range(1, 7)]
    pos = score({"base_id": "陽性対照", "group": None, "n": 6, "seed": None, "variant": "陽性対照", "F": Fpos,
                 "hash": None, "clauses": 6, "dup_of": None}, "初回だけUNSAT", run_limited(worker, (Fpos, 6, "初回だけUNSAT", True)))
    with open(os.path.join(OUT, "rows.jsonl"), "w") as f:
        for r in rows: f.write(json.dumps(r, ensure_ascii=False) + "\n")
    json.dump(pos, open(os.path.join(OUT, "positive_control.json"), "w"), ensure_ascii=False, indent=1)
    report(rows, pos)


def score(inp, name, r):
    row = {k: inp[k] for k in ("base_id", "group", "n", "seed", "variant", "hash", "clauses", "dup_of")}
    row["candidate"] = name
    if r[0] != "ok":
        row.update(status=r[0], detail=r[1] if len(r) > 1 else None); return row
    _, qs, assign, sec = r
    g = run_limited(grade_worker, (qs, inp["n"]))
    if g[0] != "ok":
        row.update(status="採点不能", detail=g[0], sec=sec); return row
    tv = g[1]
    errs = []
    for k, (q, t) in enumerate(zip(qs, tv)):
        q["truth"] = "SAT" if t else "UNSAT"
        if q["bin"] != q["truth"]:
            kind = "未決変換による偽UNSAT" if q["raw"] == "未決" else "生の誤答"
            errs.append({"pos": k, "kind": kind})
    final_ok = assign is not None and satisfies(inp["F"], assign)
    failed = not final_ok          # 既知 SAT なので、初回 UNSAT か最終割り当て不正なら探索失敗
    row.update(status="完走", queries=[{k: q[k] for k in ("prefix", "raw", "bin", "truth")} for q in qs],
               n_queries=len(qs), errors=errs, first_error=errs[0]["pos"] if errs else None,
               final_assignment=None if assign is None else [assign[v] for v in sorted(assign)],
               final_valid=final_ok, search_failed=failed, sec=sec)
    return row


def report(rows, pos):
    lines = []
    P = lambda s: (print(s), lines.append(s))
    P("\n== 集計（MIRAI-DIRECT-01-DIAG v1.0、1回実行） ==")
    for name in ("Gなし", "Gあり", "MiniSat"):
        R = [r for r in rows if r["candidate"] == name]
        done = [r for r in R if r["status"] == "完走"]
        fail = [r for r in done if r["search_failed"]]
        diag = [r for r in fail if r["errors"]]
        raw_err = sum(1 for r in done for e in r["errors"] if e["kind"] == "生の誤答")
        art_err = sum(1 for r in done for e in r["errors"] if e["kind"] != "生の誤答")
        err_but_ok = sum(1 for r in done if r["errors"] and not r["search_failed"])
        other = {}
        for r in R:
            if r["status"] != "完走": other[r["status"]] = other.get(r["status"], 0) + 1
        P(f"{name}：{len(R)} 件、完走 {len(done)}、その他 {other or 'なし'}／探索失敗 {len(fail)}、"
          f"そのうち全数採点で誤答を特定 {len(diag)}／生の誤答 {raw_err}、未決変換による偽UNSAT {art_err}／"
          f"途中で誤答しても最終証人は正しい {err_but_ok}")
        by = {}
        for r in done:
            k = (r["n"], r["group"]); b = by.setdefault(k, [0, 0]); b[0] += 1; b[1] += r["search_failed"]
        P("   （n, 群）→ 探索失敗/完走：" + "、".join(f"({n},{g}) {b[1]}/{b[0]}" for (n, g), b in sorted(by.items())))
    ms = [r for r in rows if r["candidate"] == "MiniSat"]
    ctrl_ok = all(r["status"] == "完走" and not r["errors"] and r["final_valid"] for r in ms)
    fails = [r for r in rows if r["candidate"] != "MiniSat" and r["status"] == "完走" and r["search_failed"]]
    diag_ok = all(r["errors"] for r in fails)
    arts = sum(1 for r in rows if r["status"] == "完走" for e in r["errors"] if e["kind"] != "生の誤答")
    P("\n== 診断合格条件 ==")
    P(f"・探索失敗の全件で、全数採点により二値誤答を1件以上特定：{'満たす' if diag_ok else '満たさない'}（{len(fails)} 件）")
    P(f"・対照 MiniSat：全完走・誤答0・有効証人：{'満たす' if ctrl_ok else '満たさない'}")
    P(f"・人工誤答（未決変換）：{arts} 件 → {'陽性診断の検証あり' if arts else '0 件なので陽性診断の検証は未達'}")
    pe = pos.get("errors") or []
    P(f"・陽性対照（別枠）：初回の偽UNSATを検出 {'した' if pe and pe[0]['pos'] == 0 else 'しなかった'}（{pe}）")
    open(os.path.join(OUT, "summary.txt"), "w").write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
