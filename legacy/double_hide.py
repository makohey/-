"""P対NP研究所 サタンちゃん指令「二重に隠しても拾えるか？」（ルミ実装・実測）

土台：悪魔ちゃんの反例。A: x1⊕x2⊕x3=0、B: x3⊕x4⊕x5=0（各4節、偶奇を表す8節）。
      A∧B の解8個を1つずつ禁じる幅5の「殺し節」。F_sat＝殺し節7本（(1,1,0,1,1) だけ残る）、F_unsat＝8本。
書き換えるのは偶奇の8節だけ。殺し節はそのまま。
  0段：D のまま
  1段：D → (D∨z), (D∨¬z)
  2段：D → (D∨z∨w), (D∨z∨¬w), (D∨¬z∨w), (D∨¬z∨¬w)
変数は全条件で x1..x5=1..5, z=6, w=7 の7個（0段でも z, w は自由変数として数える）。
抽出器に渡すのは節一覧だけ。さらに変数番号と節の順番をランダムに入れ替えた版を各20通り作る（シード 20261203）。

方式
  N2      前回のまま（find_where.py の cand_m3 ∪ cand_pair → confirm）。
  P+N2    【今回】符号が一か所だけ逆の節ペア (C∨v),(C∨¬v) を C 1本に置き換える操作（解消法の1ステップ。式の意味は変わらない）を
          動かなくなるまでくり返して「一段ずつ戻し」、その式に N2 をかける。
  M1      前回の前処理（Eén・Biere：自己包含・包含・変数消去）→ M0 で読む。
  SAT     minisat22, cadical153（対照。別に数える）
判定（全方式共通）
  1. 拾った偶奇を GF(2) 消去。0=1 が出れば、証拠を元の式で確かめて UNSAT。
  2. 矛盾がなければ、偶奇の解（偶奇に出る変数の上の割り当て）を全部並べる（2^10 を超えたら打ち切って未決）。
     各解 s について、元の式に「s の変数だけでできていて s で偽になる節」があれば s は潰れている。
     全部潰れていれば UNSAT（被覆の根拠）。潰れていない s は、単位伝播で残りを決め、決まらない変数を0にして元の全節で確かめ、
     通れば SAT。どれも通らなければ「未決」→ SAT ソルバーへ（自力の判定とは別に数える）。
  偶奇だけ無矛盾、では何も言わない。
検証
  SAT：元の全節で解を確かめる。UNSAT：使った偶奇が元の式から言えることを、包含／単位伝播／単位伝播＋1変数の場合分けで
  確かめ直し、さらに被覆（各 s が元の節で潰れること）を数え直す。
費用（演算回数）：戻す／候補探し／候補確認／拾う(M1)／判定／検証 を別々に数える。
"""
import itertools, random, time, json
import recover_parity as rp
from recover_parity import tick, COST, unit_conflict, required_clauses, gauss, check_solution, models, run_solver, m0, preprocess
from find_where import cand_m3, cand_pair, confirm, by_candidates
from preprocess_log import preprocess_log, verify_log, reconstruct
M1_STATE = {}

X = [1, 2, 3, 4, 5]; ZV, WV = 6, 7
A = ((1, 2, 3), 0); B = ((3, 4, 5), 0)

def kill(s): return frozenset(-(i + 1) if s[i] else (i + 1) for i in range(5))
def ab_solutions():
    return [s for s in itertools.product((0, 1), repeat=5) if (s[0] ^ s[1] ^ s[2]) == 0 and (s[2] ^ s[3] ^ s[4]) == 0]

def build(kind, stage):
    par = rp.xor_cnf(*A) + rp.xor_cnf(*B)
    keep = (1, 1, 0, 1, 1)
    kills = [kill(s) for s in ab_solutions() if kind == "UNSAT" or s != keep]
    out = []
    for D in par:
        if stage == 0: out.append(D)
        elif stage == 1: out += [D | {ZV}, D | {-ZV}]
        else: out += [D | {a * ZV, b * WV} for a in (1, -1) for b in (1, -1)]
    return out + kills, {"A": (frozenset(A[0]), A[1]), "B": (frozenset(B[0]), B[1])}

def relabel(F, truth, rng):
    perm = list(range(1, 8)); rng.shuffle(perm); mp = {i + 1: perm[i] for i in range(7)}
    G = [frozenset((1 if l > 0 else -1) * mp[abs(l)] for l in c) for c in F]; rng.shuffle(G)
    t = {k: (frozenset(mp[v] for v in vs), r) for k, (vs, r) in truth.items()}
    return G, t

# ---------- 一段ずつ戻す（今回の追加） ----------
def peel(F, key="戻す"):
    F = set(F); steps = []
    while True:
        idx = {}
        for c in F:
            for l in c:
                tick(key, len(c))
                idx.setdefault((c - {l}, abs(l)), {})[l > 0] = c
        done = set(); new = []
        for (rest, v), d in idx.items():
            tick(key)
            if len(d) == 2 and d[True] not in done and d[False] not in done:
                done |= {d[True], d[False]}; new.append(rest); steps.append((d[True], d[False], rest))
        if not new: return F, steps
        F -= done; F |= set(new)

def n2(F):
    m3 = cand_m3(F); s = set(m3)
    cands = m3 + [x for x in cand_pair(F) if x not in s]
    return {x for x in cands if confirm(F, x)}, cands

METHODS = ["N2", "P+N2", "M1"]
def extract(name, F):
    if name == "N2":
        H, cands = n2(F); return H, cands, 0
    if name == "P+N2":
        G, steps = peel(F); H, cands = n2(G); return H, cands, len(steps)
    if name == "M1":
        G, log, elim = preprocess_log(F, key="拾う")
        M1_STATE.update(G=G, log=log, elim=elim)
        return m0(G, key="拾う"), None, 0

# ---------- 判定 ----------
def up_assign(F, assign, key):
    val = dict(assign)
    changed = True
    while changed:
        changed = False
        for c in F:
            un = None; nun = 0; sat = False
            for l in c:
                tick(key); v = val.get(abs(l))
                if v is None: nun += 1; un = l
                elif v == (l > 0): sat = True; break
            if sat: continue
            if nun == 0: return None
            if nun == 1: val[abs(un)] = un > 0; changed = True
    return val

def judge(F, H, key="判定", cap=10):
    st, cert = gauss(H, key=key)
    if st == "矛盾あり": return "UNSAT候補(偶奇矛盾)", cert
    VE = sorted({v for vs, _ in H for v in vs})
    if len(VE) > cap: return "未決(偶奇の解が多すぎ)", None
    sols = []
    for bits in itertools.product((0, 1), repeat=len(VE)):
        tick(key); a = dict(zip(VE, bits))
        if all(sum(a[v] for v in vs) % 2 == r for vs, r in H): sols.append(a)
    survivors = []
    for a in sols:
        killed = False
        for c in F:
            tick(key, len(c))
            if all(abs(l) in a for l in c) and all(a[abs(l)] != (l > 0) for l in c): killed = True; break
        if not killed: survivors.append(a)
    if not survivors: return "UNSAT(被覆)", (H, sols)
    for a in survivors:
        val = up_assign(F, {v: bool(b) for v, b in a.items()}, key)
        if val is None: continue
        sol = tuple(int(val.get(v, False)) for v in range(1, 8))
        if check_solution(F, sol, key="検証"): return "SAT", sol
    return "未決(残りの条件で決まらず)", None

def derivable(F, R, key="検証"):
    if any((tick(key, len(E)) or True) and E <= R for E in F): return True
    neg = {-l for l in R}
    if unit_conflict(F, neg, key): return True
    for v in sorted({abs(l) for c in F for l in c} - {abs(l) for l in R}):
        if unit_conflict(F, neg | {v}, key) and unit_conflict(F, neg | {-v}, key): return True
    return False

def verify_unsat_cover(F, H, sols, key="検証"):
    for vs, r in H:
        for R in required_clauses(tuple(sorted(vs)), r):
            if not derivable(F, R, key): return False
    for a in sols:
        if not any((tick(key, len(c)) or True) and all(abs(l) in a for l in c) and all(a[abs(l)] != (l > 0) for l in c) for c in F):
            return False
    return True

def main():
    LOG = []
    def p(*a):
        s = " ".join(str(x) for x in a); print(s); LOG.append(s)
    rng = random.Random(20261203)
    rows = []
    for stage in (0, 1, 2):
        for kind in ("SAT", "UNSAT"):
            F0, t0 = build(kind, stage)
            versions = [(F0, t0)] + [relabel(F0, t0, rng) for _ in range(20)]
            for vi, (F, truth) in enumerate(versions):
                is_sat = bool(models(F)); assert is_sat == (kind == "SAT")
                rec = dict(stage=stage, kind=kind, v=vi, nclauses=len(F))
                for m in METHODS:
                    COST.clear(); t = time.perf_counter()
                    H, cands, nsteps = extract(m, F)
                    in_c = None if cands is None else sum(1 for x in truth.values() if x in cands)
                    found = sorted(k for k, x in truth.items() if x in H)
                    extra = [x for x in H if x not in truth.values()]
                    ok_ver = None
                    if m == "M1" and frozenset() in M1_STATE["G"]:
                        verdict = "UNSAT(前処理で空節)" if verify_log(F, M1_STATE["log"]) else "未決(検証に失敗)"
                    elif m == "M1" and not M1_STATE["G"]:
                        sol = reconstruct(M1_STATE["elim"])
                        verdict = "SAT(前処理で空の式→復元)" if check_solution(F, sol) else "未決(復元した解が通らない)"
                    else:
                        verdict, cert = judge(F, H)
                    if verdict == "UNSAT(被覆)":
                        ok_ver = verify_unsat_cover(F, cert[0], cert[1])
                        if not ok_ver: verdict = "未決(検証に失敗)"
                    if verdict.startswith("UNSAT候補"):
                        ok_ver = rp.verify_unsat(F, cert); verdict = "UNSAT(偶奇矛盾)" if ok_ver else "未決(検証に失敗)"
                    tt = time.perf_counter() - t
                    own = verdict in ("SAT", "UNSAT(被覆)", "UNSAT(偶奇矛盾)", "UNSAT(前処理で空節)", "SAT(前処理で空の式→復元)")
                    correct = own and (verdict.startswith("SAT") == is_sat)
                    wrong = own and not correct
                    rec[m] = dict(in_cands=in_c, ncands=None if cands is None else len(cands), found=found,
                                  H=sorted([sorted(vs), r] for vs, r in H), extra=len(extra), peel_steps=nsteps,
                                  verdict=verdict, own=own, correct=correct, wrong=wrong, cost=dict(COST), t=tt)
                for s in ("minisat22", "cadical153"):
                    r, st, tt = run_solver(F, s)
                    rec[s] = dict(ok=(r == is_sat), conflicts=st["conflicts"], decisions=st["decisions"], propagations=st["propagations"], t=tt)
                rows.append(rec)

    p("入力：0段・1段・2段 × {F_sat, F_unsat} × (元の番号1通り＋番号と節順の入れ替え20通り) = 126式。変数7個（x1..x5, z, w）。")
    p("節の数：0段 8+殺し節、1段 16+殺し節、2段 32+殺し節（殺し節 F_sat 7本／F_unsat 8本）。")
    keys = ["戻す", "候補探し", "候補確認", "拾う", "判定", "検証"]
    for stage in (0, 1, 2):
        R = [r for r in rows if r["stage"] == stage]
        p(""); p("=" * 90); p(f"{stage}段：{len(R)}式（SAT {sum(r['kind']=='SAT' for r in R)}／UNSAT {sum(r['kind']=='UNSAT' for r in R)}）"); p("=" * 90)
        p("方式 | 正解A,Bが候補に(平均/2) | A,Bとも確認を通過 | 想定外の偶奇 | 戻した回数(平均) | 自力判定 正/誤 | 未決→ソルバー | 未決の内訳 | 費用 " + "/".join(keys) + "（平均）| 実時間(平均µs)")
        for m in METHODS:
            M = [r[m] for r in R]
            ic = "—" if M[0]["in_cands"] is None else f"{sum(x['in_cands'] for x in M)/len(M):.2f}"
            und = {}
            for x in M:
                if not x["own"]: und[x["verdict"]] = und.get(x["verdict"], 0) + 1
            cost = "/".join(f"{sum(x['cost'].get(k,0) for x in M)/len(M):.0f}" for k in keys)
            p(f"{m} | {ic} | {sum(len(x['found'])==2 for x in M)}/{len(M)} | {sum(x['extra'] for x in M)} | {sum(x['peel_steps'] for x in M)/len(M):.1f} | "
              f"{sum(x['correct'] for x in M)}/{sum(x['wrong'] for x in M)} | {sum(not x['own'] for x in M)} | {und if und else '—'} | {cost} | {sum(x['t'] for x in M)/len(M)*1e6:.0f}")
        for s in ("minisat22", "cadical153"):
            S = [r[s] for r in R]
            p(f"SAT {s} | 正しい {sum(x['ok'] for x in S)}/{len(S)} | 衝突 {sum(x['conflicts'] for x in S)/len(S):.1f}・決定 {sum(x['decisions'] for x in S)/len(S):.1f}・伝播 {sum(x['propagations'] for x in S)/len(S):.1f} | 実時間 {sum(x['t'] for x in S)/len(S)*1e6:.0f}µs")

    p(""); p("拾えた偶奇が同じでも答えを間違えないか：元の番号の版で、F_sat と F_unsat が拾った偶奇の比較")
    for stage in (0, 1, 2):
        for m in METHODS:
            a = [r for r in rows if r["stage"] == stage and r["v"] == 0 and r["kind"] == "SAT"][0][m]
            b = [r for r in rows if r["stage"] == stage and r["v"] == 0 and r["kind"] == "UNSAT"][0][m]
            p(f"  {stage}段 {m}: F_sat の偶奇 {a['H']} → {a['verdict']} ｜ F_unsat の偶奇 {b['H']} → {b['verdict']} ｜ 偶奇は同一: {a['H']==b['H']}")
    p(""); p("2段・元の番号・F_unsat で N2 が出した候補（どこで詰まったか）")
    F, t = build("UNSAT", 2)
    H, cands = n2(F)
    nm = {1: "x1", 2: "x2", 3: "x3", 4: "x4", 5: "x5", 6: "z", 7: "w"}
    for vs, r in cands: p("  候補 " + "⊕".join(nm[v] for v in sorted(vs)) + f"={r}  → 確認 {'通過' if (vs, r) in H else '落ちた'}")
    json.dump(rows, open("rows_double.json", "w"), ensure_ascii=False, default=list)
    open("log_double.txt", "w").write("\n".join(LOG) + "\n")

if __name__ == "__main__":
    main()
