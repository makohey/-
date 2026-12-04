"""MIRAI-INTERFERENCE-01（提案：みらい／実装・実測：ルミ）。仕様はみらいの初稿どおり。
python3 experiments/interference.py [--quick]   結果は experiments/interference_rows.jsonl と _output.txt

式：X 側（3変数の偶奇 floor(0.8N) 本、各4節）と H 側（2負1正の Horn 節 N 本＋正単位 floor(N/10)＋負単位 floor(N/10)）。
    H の k 変数を X の先頭 k 変数に同一化（固定対応／別種でシャッフルした対応）。
比較腕：A 元の式＋簡単さエンジン／B 変換した式＋同じエンジン／C 変換した式＋局所専用処理／D 元の式＋MiniSat。
    エンジンは推測 G なしが主、G ありが副。各腕30秒で打ち切り。
変換：共有変数 s の H 側の出現を新変数 t に置き換え、(¬s∨t)(s∨¬t) を足す。
"""
import sys, os, json, time, random, signal, hashlib, itertools, statistics as st
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from pnplab import easy, core
from pnplab.core import xor_cnf, satisfies
from pysat.solvers import Solver

LIMIT = 30
ENGINE_HASH = hashlib.sha256(open(os.path.join(os.path.dirname(__file__), "..", "pnplab", "easy.py"), "rb").read()).hexdigest()


class Timeout(Exception):
    pass


def _alarm(sig, frm): raise Timeout


signal.signal(signal.SIGALRM, _alarm)


def timed(fn, *a):
    signal.alarm(LIMIT); t = time.perf_counter()
    try:
        r = fn(*a)
    except Timeout:
        r = ("時間切れ", f"{LIMIT}秒")
    finally:
        signal.alarm(0)
    return r, time.perf_counter() - t


# ---------- 生成 ----------
def local_formulas(N, i):
    rng = random.Random(20261204 + i)
    triples = set(); X = []
    while len(X) < int(0.8 * N):
        t = tuple(sorted(rng.sample(range(1, N + 1), 3)))
        if t in triples: continue
        triples.add(t); X.append((t, rng.randint(0, 1)))
    seen = set(); H = []
    while len(H) < N:
        a, b, c = rng.sample(range(1, N + 1), 3)
        cl = frozenset({a, -b, -c})          # a が正（2負1正）
        if cl in seen: continue
        seen.add(cl); H.append(cl)
    u = int(N / 10)
    vs = rng.sample(range(1, N + 1), 2 * u)
    H += [frozenset({v}) for v in vs[:u]] + [frozenset({-v}) for v in vs[u:]]
    return X, H


def mix(N, k, i, mode, X, H):
    """元の式（混合）と変換した式。番号：X は 1..N、H の非共有は N+1.. 、変換で足す t は 2N-k+1..2N"""
    hv = list(range(1, N + 1))
    if mode == "シャッフル":
        random.Random(20271204 + i).shuffle(hv)
    shared_h = hv[:k]                          # X の 1..k に同一化する H 側の変数
    mp = {h: j + 1 for j, h in enumerate(shared_h)}
    nxt = N + 1
    for h in range(1, N + 1):
        if h not in mp: mp[h] = nxt; nxt += 1
    n0 = 2 * N - k
    Xcl = [c for vs, r in X for c in xor_cnf(vs, r)]
    Hm = [frozenset((1 if l > 0 else -1) * mp[abs(l)] for l in c) for c in H]
    F0 = Xcl + Hm
    tmap = {s: n0 + j + 1 for j, s in enumerate(range(1, k + 1))}     # s -> t
    Ht = [frozenset((1 if l > 0 else -1) * tmap.get(abs(l), abs(l)) for l in c) for c in Hm]
    eq = [frozenset({-s, t}) for s, t in tmap.items()] + [frozenset({s, -t}) for s, t in tmap.items()]
    F1 = Xcl + Ht + eq
    return dict(F0=F0, n0=n0, F1=F1, n1=2 * N, X=X, Ht=Ht, tmap=tmap, shared=set(range(1, k + 1)))


# ---------- 比較腕 ----------
def eng(F, n, G, trace=None):
    on = easy.ALL if G else easy.ALL - {"G"}
    return easy.engine(on, trace=trace)(F, n, core.Cost())


def gauss_forced(X, fixed):
    """偶奇式に確定値を入れて掃き出す。矛盾なら None。そうでなければ (全解で共通の値, 自由変数0の解)"""
    rows = []
    for vs, r in X:
        m = 0; rr = r
        for v in vs:
            if v in fixed: rr ^= int(fixed[v])
            else: m |= 1 << v
        rows.append([m, rr])
    piv = []
    for r in rows:
        for p in piv:
            if r[0] >> p[2] & 1: r[0] ^= p[0]; r[1] ^= p[1]
        if r[0] == 0:
            if r[1]: return None
            continue
        hb = r[0].bit_length() - 1
        for p in piv:
            if p[0] >> hb & 1: p[0] ^= r[0]; p[1] ^= r[1]
        piv.append([r[0], r[1], hb])
    forced = {}; sol = {}
    for m, r, hb in piv:
        sol[hb] = bool(r)
        if m & (m - 1) == 0: forced[hb] = bool(r)
    return forced, sol


def arm_C(d):
    """局所専用処理：X は掃き出し、H は Horn の単位伝播、等値で確定値だけを両方向に伝える。固定点まで。"""
    X = d["X"]; Ht = d["Ht"]; tmap = d["tmap"]; fixed = {}
    while True:
        before = dict(fixed)
        g = gauss_forced(X, fixed)
        if g is None: return ("UNSAT", "X 側の掃き出しで 0=1")
        forced, _ = g; fixed.update(forced)
        val = easy.propagate(Ht, fixed, core.Cost())
        if val is None: return ("UNSAT", "H 側の単位伝播で矛盾")
        fixed.update(val)
        for s, t in tmap.items():
            if s in fixed and t in fixed and fixed[s] != fixed[t]: return ("UNSAT", "等値節で矛盾")
            if s in fixed and t not in fixed: fixed[t] = fixed[s]
            if t in fixed and s not in fixed: fixed[s] = fixed[t]
        if fixed == before: break
    _, xs = gauss_forced(X, fixed)
    hv = easy.propagate(Ht, fixed, core.Cost()) or {}
    n1 = d["n1"]; a = {}
    for v in range(1, n1 + 1):
        if v in fixed: a[v] = fixed[v]
        elif v in xs: a[v] = xs[v]
        elif v in hv: a[v] = hv[v]
        else: a[v] = False                      # X の自由変数は0、H の残りは偽（最小モデル）
    sol = tuple(1 if a[v] else 0 for v in range(1, n1 + 1))
    if satisfies(d["F1"], sol) and satisfies(d["F0"], sol[:d["n0"]]): return ("SAT", sol)
    return ("未決", "X の候補と H の最小モデルが等値節で食い違う")


def arm_D(F, n):
    with Solver(name="minisat22", bootstrap_with=[sorted(c) for c in F]) as s:
        s.conf_budget(5_000_000); r = s.solve_limited()
        return ("時間切れ", "衝突500万") if r is None else (("SAT", None) if r else ("UNSAT", "minisat"))


def oracle(F):
    with Solver(name="cadical153", bootstrap_with=[sorted(c) for c in F]) as s:
        return s.solve()


def summ(v):
    return v[0]


# ---------- 小さい全列挙：変換の一対一対応 ----------
def bijection_check():
    out = []
    for k in (0, 2, 4, 6):
        X, H = local_formulas(6, 0)
        d = mix(6, k, 0, "固定", X, H)
        S0 = {b for b in itertools.product((0, 1), repeat=d["n0"]) if satisfies(d["F0"], b)}
        S1 = {b for b in itertools.product((0, 1), repeat=d["n1"]) if satisfies(d["F1"], b)}
        lift = {b + tuple(b[s - 1] for s in sorted(d["tmap"])) for b in S0}
        out.append((k, len(S0), len(S1), lift == S1))
    return out


def main(quick=False):
    Ns = (20, 40) if quick else (20, 40, 80)
    seeds = range(5) if quick else range(30)
    rowsf = open(os.path.join(os.path.dirname(__file__), "interference_rows.jsonl"), "w")
    print("エンジンのハッシュ（記録の仕掛けを足した版）", ENGINE_HASH, flush=True)
    print("一対一対応の確認（N=6, k=0,2,4,6）：", bijection_check(), flush=True)
    for N in Ns:
        for i in seeds:
            X, H = local_formulas(N, i)
            FX = [c for vs, r in X for c in xor_cnf(vs, r)]
            loc = {}
            for name, F in (("X", FX), ("H", H)):
                tr = {"shared": set()}
                (r0, t0) = timed(eng, F, N, False, tr)
                (r1, t1) = timed(eng, F, N, True)
                loc[name] = dict(truth=oracle(F), A=r0[0], AG=r1[0], trace=tr)
            for k in (0, 2, 4, 8, 16):
                if k > N: continue
                for mode in ("固定", "シャッフル"):
                    d = mix(N, k, i, mode, X, H)
                    truth = oracle(d["F0"])
                    trA = {"shared": d["shared"]}
                    rA, tA = timed(eng, d["F0"], d["n0"], False, trA)
                    rAG, tAG = timed(eng, d["F0"], d["n0"], True)
                    t0 = time.perf_counter(); d2 = mix(N, k, i, mode, X, H); tconv = time.perf_counter() - t0
                    trB = {"shared": d["shared"] | set(d["tmap"].values())}
                    rB, tB = timed(eng, d["F1"], d["n1"], False, trB)
                    rBG, tBG = timed(eng, d["F1"], d["n1"], True)
                    rC, tC = timed(arm_C, d)
                    rD, tD = timed(arm_D, d["F0"], d["n0"])
                    shared_frac = sum(1 for c in d["F0"] if any(abs(l) in d["shared"] for l in c)) / len(d["F0"])
                    def ok(r):
                        if r[0] in ("SAT", "UNSAT"): return (r[0] == "SAT") == truth
                        return None
                    rec = dict(N=N, i=i, k=k, mode=mode, truth=truth, locX=loc["X"]["truth"], locH=loc["H"]["truth"],
                               locX_A=loc["X"]["A"], locH_A=loc["H"]["A"], locX_AG=loc["X"]["AG"], locH_AG=loc["H"]["AG"],
                               locH_R=loc["H"]["trace"].get("R:付け替え可", 0) > 0,
                               A=rA[0], AG=rAG[0], B=rB[0], BG=rBG[0], C=rC[0], D=rD[0],
                               A_ok=ok(rA), AG_ok=ok(rAG), B_ok=ok(rB), BG_ok=ok(rBG), C_ok=ok(rC), D_ok=ok(rD),
                               tA=tA, tAG=tAG, tB=tB + tconv, tBG=tBG + tconv, tC=tC + tconv, tD=tD, tconv=tconv,
                               shared_clause_frac=shared_frac, traceA=trA, traceB=trB, whyA=str(rA[1])[:80], whyC=str(rC[1])[:80])
                    rec["traceA"]["shared"] = len(d["shared"]); rec["traceB"]["shared"] = len(trB["shared"])
                    rowsf.write(json.dumps(rec, ensure_ascii=False) + "\n"); rowsf.flush()
            print(f"N={N} 種{i} 完了", flush=True)
    rowsf.close()


if __name__ == "__main__":
    main(quick="--quick" in sys.argv)
