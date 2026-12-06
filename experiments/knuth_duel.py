"""クヌース SAT13 との決闘：構造再設計法のフェア実測（ルミ・2026-12-07）

みらいの再戦指令への実測。アーム:
  A = SAT13(生)                      … クヌースの公開CDCLソルバー（本物をtangle/ビルド）
  B = ラボ従来（簡単さエンジン, 後戻りなし）
  C = 構造再設計 + ラボ簡単さエンジン
  D = 構造再設計 + ラボ + 残余を SAT13 へ引き継ぎ

公平化の肝:
  * D の残余引き継ぎ先も SAT13 自身。→ 解法パートは同一エンジン。Python対Cの言語差を打ち消す。
  * SAT13 の費用単位は mems（クヌース自身のハード非依存op数）。mem予算 T で決定的に打ち切る。
  * 再設計の Python 費用は別建てで報告（mems と足し合わせない）。壁時計は従。
  * 生成は種固定・凍結。族ごとに別集計。
"""
import itertools, random, subprocess, time, os, hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
SAT13 = str(HERE / "sat13" / "sat13.bin")

# ----------------------------------------------------------------------
# CNF 表現: 節のリスト、節は int の tuple（正負、変数 1..n）
# ----------------------------------------------------------------------

def nvars(F):
    return max((abs(l) for c in F for l in c), default=0)

def satisfies(F, assign):
    """assign: dict 変数->bool または 1..n の 0/1 tuple"""
    if isinstance(assign, dict):
        get = lambda v: assign.get(v, False)
    else:
        get = lambda v: assign[v - 1] == 1
    return all(any((get(abs(l))) == (l > 0) for l in c) for c in F)

def to_knuth(F):
    """クヌース式入力: 1行1節、リテラル x<var> / ~x<var>"""
    lines = []
    for c in F:
        lines.append(" ".join(("" if l > 0 else "~") + "x" + str(abs(l)) for l in c))
    return "\n".join(lines) + "\n"

def to_dimacs(F, n=None):
    n = n or nvars(F)
    out = [f"p cnf {n} {len(F)}"]
    for c in F:
        out.append(" ".join(str(l) for l in c) + " 0")
    return "\n".join(out) + "\n"

# ----------------------------------------------------------------------
# SAT13 ランナー: mem予算 T で打ち切り、mems/判定/モデルを取る
# ----------------------------------------------------------------------

def run_sat13(F, mem_budget, seed=1, wall_cap=120):
    """返り: dict(verdict in {SAT,UNSAT,TIMEOUT}, mems, model(dict or None), nodes, learned, wall)"""
    inp = to_knuth(F)
    t0 = time.perf_counter()
    try:
        p = subprocess.run([SAT13, f"T{mem_budget}", f"s{seed}"],
                           input=inp, capture_output=True, text=True, timeout=wall_cap)
    except subprocess.TimeoutExpired:
        return dict(verdict="TIMEOUT", mems=None, model=None, nodes=None, learned=None,
                    wall=time.perf_counter() - t0, note="wall-cap")
    wall = time.perf_counter() - t0
    out, err = p.stdout, p.stderr
    mems = nodes = learned = None
    for line in err.splitlines():
        if "mems" in line and "Altogether" in line:
            # "Altogether A+B mems, X bytes, N node[s], L clauses learned, ..."
            import re
            m = re.search(r"Altogether\s+([\d+]+)\s+mems", line)
            if m:
                mems = sum(int(x) for x in m.group(1).split("+"))
            mn = re.search(r"([\d]+)\s+node", line)
            if mn: nodes = int(mn.group(1))
            ml = re.search(r"([\d]+)\s+clauses learned", line)
            if ml: learned = int(ml.group(1))
    # 判定: stdout に "~" 単独なら UNSAT、リテラル列なら SAT
    body = out.strip()
    if "!SAT!" in err or (body and body != "~"):
        # モデルを解析
        model = {}
        for tok in body.split():
            neg = tok.startswith("~")
            name = tok.lstrip("~")
            if name.startswith("x"):
                model[int(name[1:])] = (not neg)
        verdict = "SAT"
    elif body == "~" or "UNSAT" in err or "!UNSAT!" in err:
        verdict = "UNSAT"; model = None
    else:
        # 予算切れ: timeout に達すると判定を出さない
        verdict = "TIMEOUT"; model = None
    return dict(verdict=verdict, mems=mems, model=model, nodes=nodes, learned=learned, wall=wall)

# ----------------------------------------------------------------------
# 生成器（種固定）
# ----------------------------------------------------------------------

def gen_php(n):
    """鳩の巣 PHP(n+1, n): n+1 羽を n 個の巣へ。UNSAT。
    変数 p[i][j] = 鳩 i が巣 j に入る (i:0..n, j:0..n-1)。"""
    var = {}
    def V(i, j):
        if (i, j) not in var: var[(i, j)] = len(var) + 1
        return var[(i, j)]
    F = []
    for i in range(n + 1):  # 各鳩はどこかの巣に
        F.append(tuple(V(i, j) for j in range(n)))
    for j in range(n):      # 各巣に鳩は1羽まで
        for i1 in range(n + 1):
            for i2 in range(i1 + 1, n + 1):
                F.append((-V(i1, j), -V(i2, j)))
    return F

def _three_regular(k, seed):
    """k 頂点の 3-正則グラフ（k は偶数）。辺のリストを返す。"""
    rng = random.Random(seed)
    for _ in range(200):
        stubs = [v for v in range(k) for _ in range(3)]
        rng.shuffle(stubs)
        edges = set(); ok = True
        for a, b in zip(stubs[0::2], stubs[1::2]):
            if a == b or (a, b) in edges or (b, a) in edges:
                ok = False; break
            edges.add((a, b))
        if ok and len(edges) == 3 * k // 2:
            return sorted(edges)
    raise RuntimeError("3-regular gen failed")

def gen_tseitin(k, seed):
    """3-正則グラフ上の Tseitin 式。各頂点に電荷、総電荷を奇数 → UNSAT（偶奇矛盾）。
    変数 = 辺。各頂点 v: その辺の XOR = charge[v]。"""
    edges = _three_regular(k, seed)
    eidx = {e: i + 1 for i, e in enumerate(edges)}
    inc = {v: [] for v in range(k)}
    for e in edges:
        inc[e[0]].append(eidx[e]); inc[e[1]].append(eidx[e])
    rng = random.Random(seed * 7 + 1)
    charge = {v: rng.randint(0, 1) for v in range(k)}
    if sum(charge.values()) % 2 == 0:  # 総電荷を奇数に → UNSAT
        charge[0] ^= 1
    F = []
    for v in range(k):
        F += xor_to_cnf(inc[v], charge[v])
    return F

def gen_xorsat(n, m, k, seed):
    """充足可能ランダム k-XOR: 解を植えて m 本の k 変数偶奇式。"""
    rng = random.Random(seed)
    plant = [rng.randint(0, 1) for _ in range(n)]
    F = []
    for _ in range(m):
        vs = rng.sample(range(1, n + 1), k)
        rhs = sum(plant[v - 1] for v in vs) % 2
        F += xor_to_cnf(vs, rhs)
    return F, plant

def gen_rand3(n, m, seed):
    """ランダム 3-SAT。"""
    rng = random.Random(seed); F = []
    for _ in range(m):
        vs = rng.sample(range(1, n + 1), 3)
        F.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
    return F

def xor_to_cnf(vs, rhs):
    """偶奇 (x_vs の和 = rhs) を CNF 2^(k-1) 本に。"""
    out = []
    for bits in itertools.product((0, 1), repeat=len(vs)):
        if sum(bits) % 2 != rhs:
            out.append(tuple(-v if b else v for v, b in zip(vs, bits)))
    return out

def sha(F):
    return hashlib.sha256(to_dimacs(F).encode()).hexdigest()[:12]

if __name__ == "__main__":
    import sys
    # まず前提確認: SAT13 は PHP / Tseitin で本当に詰まるか
    budget = int(sys.argv[1]) if len(sys.argv) > 1 else 200_000_000
    print(f"SAT13 bin: {SAT13}  mem予算 T={budget:,}\n")
    print("=== 前提確認: 解像度下界の2族で SAT13 は爆発するか ===")
    for name, F in [("PHP(9,8)", gen_php(8)), ("PHP(11,10)", gen_php(10)),
                    ("PHP(13,12)", gen_php(12)),
                    ("Tseitin k=30", gen_tseitin(30, 1)),
                    ("Tseitin k=40", gen_tseitin(40, 1)),
                    ("Tseitin k=50", gen_tseitin(50, 1))]:
        n = nvars(F)
        r = run_sat13(F, budget, wall_cap=60)
        print(f"  {name:16s} n={n:4d} 節={len(F):6d} hash={sha(F)} "
              f"-> {r['verdict']:8s} mems={r['mems']} nodes={r['nodes']} wall={r['wall']:.2f}s")

# ----------------------------------------------------------------------
# 構造再設計: XOR抽出 + GF(2)ガウス + private変数の射影消去
# ----------------------------------------------------------------------

def extract_xor(F, kmax=6):
    """同一変数集合で 2^(k-1) 本そろう節群を偶奇式として抜き、(偶奇式リスト, 残り節) を返す。"""
    groups = {}
    for c in F:
        vs = tuple(sorted(abs(l) for l in c)); neg = sum(1 for l in c if l < 0) % 2
        groups.setdefault((vs, neg), []).append(tuple(c))
    xor_eqs = []; used = set()
    for (vs, neg), cs in groups.items():
        if 2 <= len(vs) <= kmax and len(cs) == 2 ** (len(vs) - 1):
            xor_eqs.append((set(vs), 1 ^ neg)); used.update(frozenset(c) for c in cs)
    leftover = [tuple(c) for c in F if frozenset(c) not in used]
    return xor_eqs, leftover

def gf2_eliminate(eqs, prefer_vars, cost):
    """GF(2)掃き出し。prefer_vars を優先的にピボットにする（射影消去）。
    返り: ("矛盾", cert) / ("解空間", pivots, free_or_residual)。
    pivots: {pivot_var: (set_of_vars_in_row, rhs)} 最簡約化済み。"""
    rows = [(set(vs), r) for vs, r in eqs]
    pivots = {}   # var -> (rowvars, rhs)
    order = list(prefer_vars) + sorted({v for vs, _ in eqs for v in vs} - set(prefer_vars))
    for (vs, r) in rows:
        vs = set(vs); rr = r
        # 既存ピボットで簡約
        for pv, (pvs, prhs) in list(pivots.items()):
            cost.tick("消去")
            if pv in vs:
                vs ^= pvs; rr ^= prhs
        if not vs:
            if rr: return ("矛盾", None)
            continue
        # ピボット選択: prefer_vars を優先
        pv = next((v for v in order if v in vs), min(vs))
        # 既存ピボット行からこの変数を消す
        for ov, (ovs, orhs) in list(pivots.items()):
            cost.tick("消去")
            if pv in ovs:
                ovs2 = ovs ^ vs; orhs2 = orhs ^ rr
                pivots[ov] = (ovs2, orhs2)
        pivots[pv] = (vs, rr)
    return ("解空間", pivots)

def redesign(F, cost):
    """構造再設計の中核。返り dict:
      decided: "UNSAT"/None, residual: 残余CNF(SAT13/ラボへ), extend(model)->full_model, note
    手順: XOR抽出 → ガウス(private変数優先ピボット)。0=1ならUNSAT。
    private(非XOR節に出ない)変数を射影消去し、残余 = 非XOR節 + shared上の射影偶奇(CNF)。"""
    from pnplab.easy import matching_unsat
    cost.tick("構造走査", len(F))  # 構造検出のための節走査（検出費用を正直に計上）
    xor_eqs, leftover = extract_xor(F)
    n = nvars(F)
    if not xor_eqs:
        # 線形構造なし。数え上げ(Hall/マッチング)の層を試す（みらいの方法リスト準拠）。
        if matching_unsat([frozenset(c) for c in F], cost):
            return dict(decided="UNSAT", residual=None, extend=None,
                        note="数え上げ(Hall)：鳩＞巣のマッチングで即UNSAT（解像度には指数）", xor_eqs=0)
        return dict(decided=None, residual=[tuple(c) for c in F], extend=lambda m: m,
                    note="XOR構造なし・数え上げも非該当（再設計の対象なし）", xor_eqs=0)
    xor_vars = set().union(*[vs for vs, _ in xor_eqs])
    q_vars = {abs(l) for c in leftover for l in c}
    shared = xor_vars & q_vars
    private = xor_vars - q_vars
    st, piv = gf2_eliminate(xor_eqs, private, cost)
    if st == "矛盾":
        return dict(decided="UNSAT", residual=None, extend=None,
                    note="XOR系がガウスで 0=1（解像度には指数、線形代数には即）", xor_eqs=len(xor_eqs))
    # piv: pivot_var -> (rowvars, rhs)。pivot が private なら射影で消える。
    proj_eqs = []       # shared だけに残った偶奇式（CNF化して残余へ）
    private_pivots = {} # private pivot -> (rowvars, rhs) 後で復元
    for pv, (vs, r) in piv.items():
        row_free = vs - {pv}
        if pv in private:
            private_pivots[pv] = (vs, r)
            # この行が shared だけ(pv以外)なら射影式としても要る？ 行は pv で解けるので shared制約にはならない
        else:
            # pivot が shared: shared 上の偶奇制約として残す
            proj_eqs.append((vs, r))
    # private のみからなる行（pivotも含め全部private）で、shared制約になるもの = 全部privateなら復元で吸収。
    residual = [tuple(c) for c in leftover]
    proj_cnf_clauses = 0
    for vs, r in proj_eqs:
        cnf = xor_to_cnf(sorted(vs), r)
        residual += cnf; proj_cnf_clauses += len(cnf)
    def extend(model):
        full = dict(model)
        # private pivot を後ろから復元（既に最簡約なので行の自由変数は free/shared）
        for pv, (vs, r) in private_pivots.items():
            val = r
            for v in vs - {pv}:
                val ^= (1 if full.get(v, False) else 0)
            full[pv] = bool(val)
        # 残った XOR 変数で未設定のものは0
        for v in xor_vars:
            full.setdefault(v, False)
        return full
    return dict(decided=None, residual=residual, extend=extend,
                note=f"XOR {len(xor_eqs)}式を抽出・ガウス。private {len(private)}変数を射影消去、"
                     f"shared {len(shared)}変数に射影偶奇{proj_cnf_clauses}節→残余 {len(residual)}節",
                xor_eqs=len(xor_eqs))

# ----------------------------------------------------------------------
# 混合生成器
# ----------------------------------------------------------------------

def gen_tseitin_charge(k, seed, want_sat):
    edges = _three_regular(k, seed)
    eidx = {e: i + 1 for i, e in enumerate(edges)}
    inc = {v: [] for v in range(k)}
    for e in edges:
        inc[e[0]].append(eidx[e]); inc[e[1]].append(eidx[e])
    rng = random.Random(seed * 7 + 1)
    charge = {v: rng.randint(0, 1) for v in range(k)}
    parity = sum(charge.values()) % 2
    # SAT が欲しいなら総電荷を偶数、UNSAT なら奇数
    if (parity == 1) == want_sat:
        charge[0] ^= 1
    F = []
    for v in range(k):
        F += xor_to_cnf(inc[v], charge[v])
    return F, len(edges)

def gen_mix_disjoint(k_ts, seed, n3, m3):
    """充足可能: 展開Tseitin(偶電荷, 辺=変数) ∪ 別変数の植え込み3-SAT。全体SAT。"""
    ts, nedges = gen_tseitin_charge(k_ts, seed, want_sat=True)
    off = nedges
    rng = random.Random(seed * 101 + 7)
    plant = {off + i: rng.randint(0, 1) for i in range(1, n3 + 1)}
    q = []
    for _ in range(m3):
        vs = rng.sample(range(off + 1, off + n3 + 1), 3)
        # 植え込みに合う節（少なくとも1リテラル真）
        c = []
        for v in vs:
            want_true = (plant[v] == 1)
            # ランダム符号だが、全部偽にならないよう後で調整
            c.append(v if rng.random() < 0.5 else -v)
        if not any((plant[abs(l)] == 1) == (l > 0) for l in c):
            l = c[rng.randrange(3)]; v = abs(l)
            c[c.index(l)] = v if plant[v] == 1 else -v
        q.append(tuple(c))
    return ts + q, nedges

