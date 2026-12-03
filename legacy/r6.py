"""15-D R6：みらいの「境界優先・最大3件」を独立実測（ルミ）。順位ルールはみらい原案のまま。

問題（初見）：15-D の形を一般化してランダムに作る。
  変数 n 個、ブロック k 個。各ブロックは偶奇式1本（台は3〜4変数）。観測では偶奇式を直接評価する（CNF符号化の解集合と同じ）。
  あるブロック f の台を、他の2〜3ブロックの台の対称差として作る（15-D の C=A+B の形）。
  世界0：右辺を整合させる（解あり）。世界1：f の右辺だけ反転（解なし）。答えが逆のペア。
  番号を振り直しただけの重複は、変数とブロックの全並べ替えでの正準形で除く（初見の件数に足さない）。
観測：候補 (J={i,j}, S=3座標)。各世界で「ブロック i と j の両方を満たす割り当て」を S へ射影し、両世界の集合が違えば当たり。
選択（構造だけ。符号・右辺・正解・差分一覧は使わない）：
  T = V_i △ V_j、キー (-|S∩T|, |T|, J の番号列, S の番号列) の昇順で先頭3件（みらい原案）。
比較：①みらい上位3 ②同じ候補範囲から重複なし一様無作為3（固定種20通り）③全件。
評価：全件の差分一覧は評価のときだけ作る。3件で差が見つからなければ「未決」（SAT/UNSAT は判定しない）。
"""
import itertools, random, time, statistics as st, json

def xor_sols(vs, r):
    return [a for a in itertools.product((0, 1), repeat=len(vs)) if sum(a) % 2 == r]

def gen(rng, n, k):
    while True:
        V = list(range(1, n + 1))
        base = [frozenset(rng.sample(V, rng.choice((3, 4)))) for _ in range(k - 1)]
        m = rng.choice((2, 3)) if k - 1 >= 3 else 2
        sub = rng.sample(range(k - 1), m)
        f = frozenset()
        for i in sub: f = f ^ base[i]
        if len(f) not in (3, 4) or f in base: continue
        blocks = base + [f]
        if len({b for b in blocks}) < k: continue
        U = sorted(set().union(*blocks))
        if len(U) < n - 1: continue
        ren = {v: i + 1 for i, v in enumerate(U)}; n_used = len(U)
        blocks = [frozenset(ren[v] for v in b) for b in blocks]; base = blocks[:-1]; f = blocks[-1]
        r = [rng.randint(0, 1) for _ in range(k - 1)]
        rf = 0
        for i in sub: rf ^= r[i]
        order = list(range(k)); rng.shuffle(order)            # f の位置を隠す
        B = [blocks[o] for o in order]; R0 = [(r + [rf])[o] for o in order]
        fi = order.index(k - 1); R1 = list(R0); R1[fi] ^= 1
        return dict(n=n_used, blocks=B, R0=R0, R1=R1, f=fi)

def canon(inst):
    n = inst["n"]; best = None
    for p in itertools.permutations(range(1, n + 1)):
        mp = dict(zip(range(1, n + 1), p))
        key = tuple(sorted((tuple(sorted(mp[v] for v in b)), r0, r1) for b, r0, r1 in zip(inst["blocks"], inst["R0"], inst["R1"])))
        if best is None or key < best: best = key
    return (n, best)

def shuffle(inst, rng):
    n = inst["n"]; p = list(range(1, n + 1)); rng.shuffle(p); mp = dict(zip(range(1, n + 1), p))
    order = list(range(len(inst["blocks"]))); rng.shuffle(order)
    return dict(n=n, blocks=[frozenset(mp[v] for v in inst["blocks"][o]) for o in order],
                R0=[inst["R0"][o] for o in order], R1=[inst["R1"][o] for o in order], f=order.index(inst["f"]))

def candidates(inst):
    k = len(inst["blocks"]); n = inst["n"]
    return [(J, S) for J in itertools.combinations(range(k), 2) for S in itertools.combinations(range(1, n + 1), 3)]

def mirai_top3(inst, cnt):
    V = inst["blocks"]; best = []
    for J in itertools.combinations(range(len(V)), 2):
        T = V[J[0]] ^ V[J[1]]; cnt["集合操作"] += len(V[J[0]]) + len(V[J[1]])
        for S in itertools.combinations(range(1, inst["n"] + 1), 3):
            cnt["採点した候補"] += 1; cnt["集合操作"] += 3
            key = (-len(set(S) & T), len(T), J, S)
            best.append(key); best.sort(); best = best[:3]
    return [(k[2], k[3]) for k in best]

def observe(inst, cand, cnt):
    """両世界で、ブロック J の両方を満たす割り当てを S へ射影して比較（総当たりで実計算）"""
    J, S = cand; V = inst["blocks"]
    U = sorted(V[J[0]] | V[J[1]] | set(S))
    out = []
    for R in (inst["R0"], inst["R1"]):
        proj = set()
        for bits in itertools.product((0, 1), repeat=len(U)):
            cnt["射影で調べた割り当て"] += 1
            a = dict(zip(U, bits))
            if all(sum(a[v] for v in V[j]) % 2 == R[j] for j in J): proj.add(tuple(a[v] for v in S))
        cnt["射影"] += 1; out.append(proj)
    return out[0] != out[1]

def new_cnt(): return {"採点した候補": 0, "集合操作": 0, "射影": 0, "射影で調べた割り当て": 0}

def run_method(inst, name, rng=None):
    cnt = new_cnt(); t0 = time.perf_counter()
    if name == "みらい上位3": chosen = mirai_top3(inst, cnt)
    elif name == "無作為3":
        C = candidates(inst); cnt["採点した候補"] = 0; chosen = rng.sample(C, min(3, len(C)))
    else: chosen = candidates(inst)
    t1 = time.perf_counter()
    hits = [observe(inst, c, cnt) for c in chosen]
    t2 = time.perf_counter()
    first = next((i + 1 for i, h in enumerate(hits) if h), None)
    return dict(hit=first is not None, first=first, t_sel=t1 - t0, t_obs=t2 - t1, t=t2 - t0, cnt=cnt, chosen=chosen)

def main():
    LOG = []
    def p(*a):
        s = " ".join(str(x) for x in a); print(s); LOG.append(s)
    rng = random.Random(20261204)
    seen = set(); insts = []; raw = 0; dup = 0
    CONF = ((6, 3), (6, 4), (7, 3), (7, 4))
    for n, k in CONF:
        made = 0; tries = 0
        while made < 15 and tries < 400:
            inst = gen(rng, n, k); raw += 1; tries += 1
            c = canon(inst)
            if c in seen: dup += 1; continue
            seen.add(c); inst["conf"] = (n, k); insts.append(inst); made += 1
        p(f"  設定 変数≦{n}, ブロック{k}: 初見 {made} 件（{tries} 回生成）")
    p(f"初見の問題 {len(insts)} 件（生成 {raw} 回、番号の振り直しだけの重複 {dup} 件を除外）。固定種 20261204。")

    # 検算用の既知例（成績には入れない）：交差分割 15-D（A=123, B=345, C=124y ⊕ ... の2ブロック版は R6 の外れ例）
    known = dict(n=6, blocks=[frozenset({1,2,3}), frozenset({3,4,5}), frozenset({1,2,4,5})], R0=[0,0,0], R1=[0,0,1], f=2)
    kc = new_cnt(); top = mirai_top3(known, kc)
    p("検算（既知例 A=123, B=345, C=1245、成績外）：みらい上位3 =", [((chr(65+J[0]), chr(65+J[1])), S) for J, S in top], "※原案の手計算は (AC,345),(BC,123),(AB,124)")

    srng = random.Random(77)
    rows = []
    for idx, inst in enumerate(insts):
        allr = run_method(inst, "全件")
        diffs = sum(1 for c in candidates(inst) if observe(inst, c, new_cnt()))
        rec = dict(id=idx, n=inst["conf"][0], k=len(inst["blocks"]), ncand=len(candidates(inst)), ndiff=diffs, all=allr)
        for label, I in (("元の番号", inst), ("シャッフル", shuffle(inst, srng))):
            rec[label] = dict(top=run_method(I, "みらい上位3"),
                              rand=[run_method(I, "無作為3", random.Random(1000 + s)) for s in range(20)])
        rows.append(rec)

    main_rows = [r for r in rows if r["ndiff"] > 0]; none_rows = [r for r in rows if r["ndiff"] == 0]
    p(f"全件で差がある問題（主分母）{len(main_rows)} 件／全件でも差がない問題（別集計）{len(none_rows)} 件")
    p(f"候補数 平均 {st.mean(r['ncand'] for r in rows):.1f}、差のある候補の割合 平均 {st.mean(r['ndiff']/r['ncand'] for r in main_rows)*100:.2f}%")
    for label in ("元の番号", "シャッフル"):
        p(""); p(f"===== {label}（主分母 {len(main_rows)} 件）=====")
        T = [r[label]["top"] for r in main_rows]
        hit_top = sum(x["hit"] for x in T)
        rand_rates = [sum(r[label]["rand"][s]["hit"] for r in main_rows) / len(main_rows) for s in range(20)]
        firsts = [x["first"] for x in T if x["hit"]]
        p(f"みらい上位3：3件以内に差 {hit_top}/{len(main_rows)} = {hit_top/len(main_rows)*100:.1f}%｜最初の当たり順位 1位 {firsts.count(1)}・2位 {firsts.count(2)}・3位 {firsts.count(3)}")
        p(f"無作為3（20種）：当たり率 平均 {st.mean(rand_rates)*100:.1f}%、標準偏差 {st.pstdev(rand_rates)*100:.1f}%、最小 {min(rand_rates)*100:.1f}%、最大 {max(rand_rates)*100:.1f}%")
        p(f"全件：当たり率 100%（主分母の定義どおり）")
        def costs(xs):
            return (f"選ぶ {st.mean(x['t_sel'] for x in xs)*1e6:.0f}µs・観測 {st.mean(x['t_obs'] for x in xs)*1e6:.0f}µs・合計 {st.mean(x['t'] for x in xs)*1e6:.0f}µs｜"
                    f"採点 {st.mean(x['cnt']['採点した候補'] for x in xs):.0f}件・集合操作 {st.mean(x['cnt']['集合操作'] for x in xs):.0f}・射影 {st.mean(x['cnt']['射影'] for x in xs):.1f}回（両世界）・調べた割り当て {st.mean(x['cnt']['射影で調べた割り当て'] for x in xs):.0f}")
        p("費用 みらい上位3：" + costs(T))
        p("費用 無作為3　　：" + costs([x for r in main_rows for x in r[label]["rand"]]))
        p("費用 全件　　　　：" + costs([r["all"] for r in main_rows]))
        miss = [r for r in main_rows if not r[label]["top"]["hit"]]
        if miss:
            r = miss[0]; inst = insts[r["id"]] if label == "元の番号" else None
            if inst:
                p(f"外れの例（元の番号）：ブロック台 {[sorted(b) for b in inst['blocks']]}、反転したブロック {inst['f']}、選んだ3件 {r[label]['top']['chosen']}、差のある候補数 {r['ndiff']}/{r['ncand']}")
    p(""); p("内訳（元の番号、主分母）：n, k ごとの当たり率 みらい上位3 ／ 無作為3（20種平均）")
    for n, k in CONF:
        R = [r for r in main_rows if r["n"] == n and r["k"] == k]
        if not R: continue
        a = sum(r["元の番号"]["top"]["hit"] for r in R) / len(R)
        b = st.mean(sum(r["元の番号"]["rand"][s]["hit"] for r in R) / len(R) for s in range(20))
        p(f"  変数≦{n}, k={k}: {len(R)}件 | {a*100:.0f}% ／ {b*100:.1f}%")
    json.dump([{k: v for k, v in r.items() if k not in ("all",)} | {"all_hit": r["all"]["hit"]} for r in rows], open("rows_r6.json", "w"), ensure_ascii=False, default=str)
    open("log_r6.txt", "w").write("\n".join(LOG) + "\n")

if __name__ == "__main__":
    main()
