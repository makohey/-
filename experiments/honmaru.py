"""所長特別指令「本丸直接攻略」の計算（ルミ）。探索的。盲検実験とは無関係で、本番の種・鍵には触れない。

1. 補題2（観測一致の判定条件）の全数照合
   偶奇の連立 A x = r の部分系 T（変える式 c を含む）と座標 S について、
   「T_0 と T_1 の解を S へ射影した集合が一致する」⇔「A_T[:, Sの外] z = e_c が解ける」（両方とも無矛盾のとき）
   を、15-D 第2ラウンド・窓4系・小さい Tseitin の全ての (T, S) で、全列挙と突き合わせる。重み（ファイバーの本数）の一致も見る。
2. 観測では見えないのに、多項式時間で解ける例（補題の「破れ目」）
   Tseitin（奇）で、解消法系の MiniSat の衝突数と、掃き出し法の手数を並べる。
使い方：python3 experiments/honmaru.py
"""
import sys, os, itertools, random, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from pnplab import core, shelf, methods
from pysat.solvers import Solver


def sols(n, cons):
    """cons: [(変数の組, 右辺)]。0始まりの変数。全列挙で解のマスク一覧"""
    out = []
    for m in range(2 ** n):
        if all(sum((m >> v) & 1 for v in vs) % 2 == r for vs, r in cons): out.append(m)
    return out


def proj(ms, S):
    return sorted(sum(((m >> v) & 1) << j for j, v in enumerate(S)) for m in ms)


def solvable(rows, rhs, cols):
    """GF(2) で、列 cols だけを使って rows z = rhs が解けるか。rows は変数集合のリスト"""
    R = [[sum(1 << j for j, v in enumerate(cols) if v in row), b] for row, b in zip(rows, rhs)]
    piv = []
    for r in R:
        for p in piv:
            if r[0] >> p[2] & 1: r[0] ^= p[0]; r[1] ^= p[1]
        if r[0] == 0:
            if r[1]: return False
            continue
        hb = r[0].bit_length() - 1
        for p in piv:
            if p[0] >> hb & 1: p[0] ^= r[0]; p[1] ^= r[1]
        piv.append([r[0], r[1], hb])
    return True


def check_lemma(name, n, cons, c):
    """cons の c 番目の右辺を 0/1 で変えた2つの系について、全ての T∋c、全ての S で補題2を照合"""
    others = [i for i in range(len(cons)) if i != c]
    tot = agree = mism = wmism = 0
    for k in range(len(others) + 1):
        for Tset in itertools.combinations(others, k):
            T = list(Tset) + [c]
            sys0 = [(cons[i][0], cons[i][1] if i != c else 0) for i in T]
            sys1 = [(cons[i][0], cons[i][1] if i != c else 1) for i in T]
            s0, s1 = sols(n, sys0), sols(n, sys1)
            for r in range(n + 1):
                for S in itertools.combinations(range(n), r):
                    tot += 1
                    eq_set = sorted(set(proj(s0, S))) == sorted(set(proj(s1, S)))
                    eq_w = proj(s0, S) == proj(s1, S)
                    if s0 and s1:
                        out = [v for v in range(n) if v not in S]
                        pred = solvable([set(cons[i][0]) for i in T], [1 if i == c else 0 for i in T], out)
                    else:
                        pred = (not s0) and (not s1)
                    if pred == eq_set: agree += 1
                    else: mism += 1
                    if eq_set != eq_w: wmism += 1
    print(f"{name}：(T,S) {tot} 組、補題どおり {agree}、食い違い {mism}、集合は一致で重みだけ違う {wmism}")
    return mism == 0 and wmism == 0


def tseitin_cons(vertices, seed, odd=True):
    rng = random.Random(seed)
    while True:
        stubs = [v for v in range(vertices) for _ in range(3)]; rng.shuffle(stubs)
        edges = [tuple(sorted(stubs[i:i + 2])) for i in range(0, len(stubs), 2)]
        if all(a != b for a, b in edges) and len(set(edges)) == len(edges): break
    charge = [0] * vertices; charge[0] = 1 if odd else 0
    return len(edges), [(tuple(i for i, e in enumerate(edges) if v in e), charge[v]) for v in range(vertices)]


def main():
    print("== 1. 補題2（観測一致の判定条件）の全数照合 ==")
    ok = True
    ok &= check_lemma("15-D 第2ラウンド（A,B,C_b）", 5, [((0, 1, 2), 0), ((2, 3, 4), 0), ((0, 1, 3, 4), 0)], 2)
    ok &= check_lemma("窓4系（A,B,C_b）", 7, [((0, 1, 2, 3), 0), ((3, 4, 5, 6), 0), ((0, 1, 2, 4, 5, 6), 0)], 2)
    for v, sd in ((4, 1), (6, 2), (6, 5)):
        n, cons = tseitin_cons(v, sd)
        ok &= check_lemma(f"Tseitin 頂点{v}（変数{n}、種{sd}）", n, cons, 0)
    print("補題2の照合：", "全部一致" if ok else "食い違いあり")

    print("\n== 2. 観測では見えないのに、多項式時間で解ける（Tseitin 奇・3正則） ==")
    print("頂点 | 変数 | 節 | MiniSat 衝突 | MiniSat 秒 | 掃き出しの判定手数 | 掃き出し秒 | 掃き出しの判定")
    for v in (10, 14, 18, 22, 26, 30, 34):
        name, F, n, _ = shelf.tseitin(v, 7, odd=True)
        t = time.perf_counter()
        with Solver(name="minisat22", bootstrap_with=[sorted(c) for c in F]) as s:
            s.conf_budget(2_000_000); r = s.solve_limited(); st = s.accum_stats()
        tm = time.perf_counter() - t
        cost = core.Cost(); t = time.perf_counter(); res = methods.parity_method()(F, n, cost); tg = time.perf_counter() - t
        ms = "未決（予算切れ）" if r is None else ("UNSAT" if r is False else "SAT")
        print(f"{v} | {n} | {len(F)} | {st['conflicts']}（{ms}） | {tm:.2f} | {cost.c.get('判定', 0)} | {tg:.3f} | {res[0]}")


if __name__ == "__main__":
    main()


# ===== 3. 精査（悪魔ちゃん）を受けた追加：定理A の届く範囲 κ(t) =====
# κ(t) = |T|≤t（T∋c、両系とも無矛盾）の観測で、条件 (iii) が崩れる最小の |S|。|S|<κ(t) なら (t,|S|) 観測では見分けられない。
# 片方が矛盾する T（例：Tseitin で T=全部）は S=∅ で割れるので、別に「大域の観測が要る t」として記録する。
def kappa(n, cons, c, tmax):
    others = [i for i in range(len(cons)) if i != c]
    best = {}
    for k in range(min(tmax, len(cons)) ):
        for Tset in itertools.combinations(others, k):
            T = list(Tset) + [c]; t = len(T)
            rows = [set(cons[i][0]) for i in T]
            # 両系とも無矛盾か：c の行が T の他の行の和で書けなければ両方無矛盾（他の行は元の系が無矛盾なので無矛盾）
            if not solvable([set(cons[i][0]) for i in Tset] or [set()], [0] * max(1, len(Tset)), list(range(n))):
                continue
            dep = solvable_rowspan([set(cons[i][0]) for i in Tset], set(cons[c][0]), n)
            if dep:
                best[t] = min(best.get(t, 99), 0); continue
            for r in range(0, n + 1):
                if best.get(t, 99) <= r: break
                hit = False
                for S in itertools.combinations(range(n), r):
                    out = [v for v in range(n) if v not in S]
                    if not solvable(rows, [1 if i == c else 0 for i in T], out): hit = True; break
                if hit: best[t] = min(best.get(t, 99), r); break
    out = {}; cur = 99
    for t in sorted(best):
        cur = min(cur, best[t]); out[t] = cur
    return out


def solvable_rowspan(rows, target, n):
    """target（変数集合）が rows の GF(2) 和で書けるか"""
    basis = []
    def vec(s): return sum(1 << v for v in s)
    for r in rows:
        x = vec(r)
        for b in basis:
            if x ^ b < x: x ^= b
        if x: basis.append(x); basis.sort(reverse=True)
    x = vec(target)
    for b in basis:
        if x ^ b < x: x ^= b
    return x == 0


def main3():
    print("\n== 3. 定理A の届く範囲 κ(t)（精査を受けた追加） ==")
    print("系 | 変えた式 c の台の大きさ | κ(t)：t=式の数の上限 → 見分けるのに要る最小の座標数")
    cases = [("15-D 第2ラウンド", 5, [((0, 1, 2), 0), ((2, 3, 4), 0), ((0, 1, 3, 4), 0)], 2),
             ("窓4系", 7, [((0, 1, 2, 3), 0), ((3, 4, 5, 6), 0), ((0, 1, 2, 4, 5, 6), 0)], 2)]
    for v, sd in ((4, 1), (6, 2), (6, 5), (8, 3), (8, 4)):
        n, cons = tseitin_cons(v, sd); cases.append((f"Tseitin 頂点{v} 種{sd}", n, cons, 0))
    for name, n, cons, c in cases:
        k = kappa(n, cons, c, len(cons))
        print(f"{name} | {len(cons[c][0])} | " + "、".join(f"t≤{t}→{x}" for t, x in k.items()))


if __name__ == "__main__":
    main3()
