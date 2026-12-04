"""候補①「難しい式に隠れた簡単さの量」（登録：ルミ、2026-12-04。登録ページの条件どおり）
python3 experiments/hidden_easy.py [--calib]
  --calib  本計測と重ならない種（n=20、種 1〜6）で道具の動作確認だけをする
"""
import sys, os, json, random, signal, time, itertools, statistics as st
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from pnplab import easy, shelf, core, methods as M
from pnplab.core import satisfies
from pysat.solvers import Solver

LIMIT = 60
class Timeout(Exception): pass
def _alarm(s, f): raise Timeout
signal.signal(signal.SIGALRM, _alarm)
def timed(fn, *a):
    signal.alarm(LIMIT); t = time.perf_counter()
    try: r = fn(*a)
    except Timeout: r = "時間切れ"
    finally: signal.alarm(0)
    return r, time.perf_counter() - t

P = lambda a: -abs(a) if a > 0 else abs(a)     # 「a が付け替え後に正」を表す f 変数のリテラル


def max_renamable_subset(F, n, seeds):
    """1. 付け替えで Horn になる節の集まり（見つけた下限）。各節に選択変数を付け、増分 SAT で足せるか調べる"""
    best = 0; best_set = None
    for sd in seeds:
        order = list(range(len(F))); random.Random(sd).shuffle(order)
        with Solver(name="minisat22") as s:
            sel = {}
            for ci in order:
                sv = n + 1 + ci; sel[ci] = sv
                for a, b in itertools.combinations(F[ci], 2):
                    s.add_clause([-sv, -P(a), -P(b)])
            kept = []
            for ci in order:
                if s.solve(assumptions=kept + [sel[ci]]): kept.append(sel[ci])
        if len(kept) > best:
            best = len(kept); best_set = [ci for ci in order if sel[ci] in kept]
    return best, best_set


def flip_conflict_vars(F):
    """付け替えの 2-SAT が解けなければ、f_v と ¬f_v が同じ強連結成分に入る変数の一覧を返す。解ければ []"""
    vs = sorted({abs(l) for c in F for l in c})
    idx = {}
    for v in vs: idx[v] = len(idx); idx[-v] = len(idx)
    adj = [[] for _ in idx]
    for c in F:
        for a, b in itertools.combinations(c, 2):
            x, y = -P(a), -P(b)
            adj[idx[-x]].append(idx[y]); adj[idx[-y]].append(idx[x])
    comp = easy.scc(adj)
    return [v for v in vs if comp[idx[v]] == comp[idx[-v]]]


def deletion_backdoor(F):
    """2. 削除バックドア（見つけた上限）：衝突している変数のうち一番多く出るものを消す、をくり返す"""
    B = []; G = [frozenset(c) for c in F]
    while True:
        bad = flip_conflict_vars(G)
        if not bad: return B, G
        cnt = {v: 0 for v in bad}
        for c in G:
            for l in c:
                if abs(l) in cnt: cnt[abs(l)] += 1
        v = max(bad, key=lambda u: (cnt[u], -u))
        B.append(v); G = [frozenset(l for l in c if abs(l) != v) for c in G]


def solve_with_backdoor(F, n, B):
    """B の 2^|B| 通りを全部置き、それぞれを付け替え Horn として解く（R 部品と同じ考え方）"""
    all_unsat = True
    for bits in itertools.product((0, 1), repeat=len(B)):
        a = {v: bool(b) for v, b in zip(B, bits)}
        G = easy.simplify(F, a)
        if any(len(c) == 0 for c in G): continue
        fl = easy.horn_flip(G, core.Cost())
        assert fl is not None or not G, "削除バックドアの枝が付け替え Horn になっていない"
        if not G:
            sol = tuple(1 if a.get(v, False) else 0 for v in range(1, n + 1))
            if satisfies(F, sol): return "SAT"
            all_unsat = False; continue
        H = [frozenset(-l if fl.get(abs(l)) else l for l in c) for c in G]
        val = easy.propagate(H, {}, core.Cost())
        if val is None: continue
        full = dict(a)
        for v in fl: full[v] = (not val.get(v, False)) if fl[v] else val.get(v, False)
        sol = tuple(1 if full.get(v, False) else 0 for v in range(1, n + 1))
        if satisfies(F, sol): return "SAT"
        all_unsat = False
    return "UNSAT" if all_unsat else "未決"


def spearman(x, y):
    def ranks(v):
        o = sorted(range(len(v)), key=lambda i: v[i]); r = [0] * len(v); i = 0
        while i < len(o):
            j = i
            while j + 1 < len(o) and v[o[j + 1]] == v[o[i]]: j += 1
            for k in range(i, j + 1): r[o[k]] = (i + j) / 2
            i = j + 1
        return r
    if len(x) < 3: return None
    rx, ry = ranks(x), ranks(y)
    mx, my = st.mean(rx), st.mean(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = (sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry)) ** 0.5
    return num / den if den else None


def measure(name, F, n, i):
    truth = I_truth(F)
    (sub, tsub) = timed(max_renamable_subset, F, n, [60261204 + 20 * i + r for r in range(20)])
    (bd, tbd) = timed(deletion_backdoor, F)
    rec = dict(name=name, n=n, m=len(F), truth=truth, tsub=tsub, tbd=tbd)
    if sub != "時間切れ":
        size, S = sub
        assert easy.horn_flip([F[c] for c in S], core.Cost()) is not None, "下限の節集合が付け替え Horn でない"
        rec["horn_frac"] = size / len(F)
    else: rec["horn_frac"] = None
    if bd != "時間切れ":
        B, G = bd; rec["B"] = len(B)
        assert easy.horn_flip(G, core.Cost()) is not None
        if len(B) <= 12:
            (r, tb) = timed(solve_with_backdoor, F, n, B); rec["bd_solve"] = r; rec["t_bd_solve"] = tb
            if r in ("SAT", "UNSAT"): assert (r == "SAT") == truth, "削除バックドアの解き方が誤判定"
        else: rec["bd_solve"] = "12変数超"
    else: rec["B"] = None
    for label, m in (("eng", easy.engine(easy.ALL - {"G"})), ("engG", easy.engine()), ("bd4", easy.backdoor(4))):
        (r, t) = timed(m, F, n, core.Cost())
        v = r if r == "時間切れ" else r[0]
        if v in ("SAT", "UNSAT"): assert (v == "SAT") == truth, f"{label} 誤判定"
        rec[label] = v; rec["t_" + label] = t
    c = core.Cost(); M.solver("minisat22")(F, n, c); rec["conflicts"] = c.c.get("衝突", 0)
    return rec


def I_truth(F):
    with Solver(name="cadical153", bootstrap_with=[sorted(c) for c in F]) as s: return s.solve()


def main(calib=False):
    out = []
    def p(*a):
        s = " ".join(str(x) for x in a); print(s, flush=True); out.append(s)
    if calib:
        for i in range(1, 7):
            name, F, n, _ = shelf.random3(20, 4.26, i)
            r = measure(name, F, n, 1000 + i)
            p(json.dumps({k: (round(v, 3) if isinstance(v, float) else v) for k, v in r.items()}, ensure_ascii=False))
            assert r["truth"] == core.truth(F, n)
        p("動作確認：誤判定なし、下限の節集合と削除バックドアの確認も通った（n=20、種1〜6、本計測と重ならない）")
        return
    rows = []
    f = open(os.path.join(os.path.dirname(__file__), "hidden_easy_rows.jsonl"), "w")
    for n in (50, 100):
        for d in (3.0, 4.26, 5.0):
            for i in range(40):
                name, F, nn, _ = shelf.random3(n, d, 50261204 + i)
                r = measure(name, F, nn, i); r["d"] = d; rows.append(r)
                f.write(json.dumps(r, ensure_ascii=False) + "\n"); f.flush()
            p(f"n={n} 密度{d} 完了")
    f.close()
    p("\n# 候補① 実出力（集計）")
    p("| n | 密度 | 層 | 件数 | Horn になる節の割合（見つけた下限）中央値 | 削除バックドアの大きさ（見つけた上限）中央値 | B≦12 で全通り解けた | エンジン G なし決定 | G あり決定 | backdoor(4) 決定 | MiniSat 衝突 中央値 |")
    p("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    for n in (50, 100):
        for d in (3.0, 4.26, 5.0):
            for tr, lab in ((True, "解あり"), (False, "解なし")):
                S = [r for r in rows if r["n"] == n and r["d"] == d and r["truth"] == tr]
                if not S: p(f"| {n} | {d} | {lab} | 0 | — | — | — | — | — | — | — |"); continue
                hf = [r["horn_frac"] for r in S if r["horn_frac"] is not None]; bb = [r["B"] for r in S if r["B"] is not None]
                dec = lambda k: sum(r[k] in ("SAT", "UNSAT") for r in S)
                p(f"| {n} | {d} | {lab} | {len(S)} | {st.median(hf):.3f} | {st.median(bb)} | {sum(r.get('bd_solve') in ('SAT','UNSAT') for r in S)} | {dec('eng')} | {dec('engG')} | {dec('bd4')} | {st.median(r['conflicts'] for r in S):.0f} |")
    p("\n## 順位相関（スピアマン）：同じ n・密度・層の中で")
    p("| n | 密度 | 層 | Horn割合 × MiniSat衝突 | バックドア上限 × MiniSat衝突 | Horn割合 × backdoor(4)決定(1/0) |"); p("| --- | --- | --- | --- | --- | --- |")
    for n in (50, 100):
        for d in (3.0, 4.26, 5.0):
            for tr, lab in ((True, "解あり"), (False, "解なし")):
                S = [r for r in rows if r["n"] == n and r["d"] == d and r["truth"] == tr and r["horn_frac"] is not None and r["B"] is not None]
                if len(S) < 5: continue
                fmt = lambda v: "—" if v is None else f"{v:+.2f}"
                p(f"| {n} | {d} | {lab}（{len(S)}件） | {fmt(spearman([r['horn_frac'] for r in S], [r['conflicts'] for r in S]))} | "
                  f"{fmt(spearman([r['B'] for r in S], [r['conflicts'] for r in S]))} | {fmt(spearman([r['horn_frac'] for r in S], [1 if r['bd4'] in ('SAT','UNSAT') else 0 for r in S]))} |")
    to = sum(1 for r in rows if r["horn_frac"] is None or r["B"] is None or "時間切れ" in (r["eng"], r["engG"], r["bd4"]))
    p(f"\n打ち切り（60秒）が1つでもあった問題：{to} 件。誤判定：0（全判定を正解と照合し、食い違えば止まる作り）")
    open(os.path.join(os.path.dirname(__file__), "hidden_easy_output.txt"), "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    main(calib="--calib" in sys.argv)
