"""みらいの自己反証 第5項の追加対照（司令塔ルミ承認・別枠の追試。凍結済み v1.0 主実験は変更しない）と、
MIRAI-DIRECT-02 第4節の構成（出現ごとに変数を分け、等式で貼り合わせる）の小規模照合。実装・実測：ルミ。
"""
import sys, os, itertools, random, json
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mirai_direct_diag as M

def run_control(name, F, n, forced_index):
    """forced_index 番目の照会だけ強制 UNSAT、他は全列挙の真値"""
    count = [0]
    def dec(q, nn):
        k = count[0]; count[0] += 1
        return "UNSAT" if k == forced_index else ("SAT" if M.truth(q, nn) else "UNSAT")
    qs, assign = M.self_reduce(F, n, dec)
    errs = [k for k, q in enumerate(qs) if q["bin"] != ("SAT" if M.truth(q["formula"], n) else "UNSAT")]
    ok = assign is not None and M.satisfies(F, assign)
    print(f"{name}：照会 {len(qs)} 回、誤答の位置 {errs}、最終割り当て {None if assign is None else [assign[v] for v in sorted(assign)]}、元式で{'有効' if ok else '不正'}")
    return errs, ok

print("== 追加対照（別枠） ==")
e1, ok1 = run_control("対照A：n=6・全変数0の単位節・x1=0 の照会（2回目）だけ強制UNSAT", [(-v,) for v in range(1, 7)], 6, 1)
print("   期待どおりか：", e1 == [1] and not ok1, "（第2照会が偽UNSAT、以後は正しくUNSAT、最終証人は不正）")
e2, ok2 = run_control("対照B：n=2・F=(x2)・x1=0 の照会（2回目）だけ強制UNSAT", [(2,)], 2, 1)
print("   期待どおりか：", e2 == [1] and ok2, "（途中で誤答があっても最終証人は有効）")

print("\n== MIRAI-DIRECT-02 第4節：出現分割＋等式接着の照合 ==")
def split(F, n):
    occ = []; A = []
    for c in F:
        cl = []
        for l in c:
            y = len(occ) + 1; occ.append(abs(l)); cl.append(y if l > 0 else -y)
        A.append(tuple(cl))
    B = []
    first = {}
    for y, v in enumerate(occ, 1):
        if v in first: x = first[v]; B += [(-x, y), (x, -y)]
        else: first[v] = y
    return A, B, len(occ)
rng = random.Random(20261206)
bad = 0; tot = 0; sat = 0
for n in (4, 5, 6):
    for m in (2 * n, 4 * n, 6 * n):
        for _ in range(30):
            F = [tuple(rng.choice((1, -1)) * v for v in rng.sample(range(1, n + 1), 3)) for _ in range(m)] if n >= 3 else []
            A, B, N = split(F, n)
            t0 = M.truth(F, n)
            # A∧B の充足判定（N は最大 3m、全列挙は重いので MiniSat と全列挙で小さいものだけ）
            from pysat.solvers import Solver
            with Solver(name="cadical153", bootstrap_with=[list(c) for c in A + B]) as s: t1 = s.solve()
            tot += 1; sat += t0; bad += (t0 != t1)
            # A 単独・B 単独が常に充足可能（A は節が変数を共有しない、B は等式だけ）
            with Solver(name="cadical153", bootstrap_with=[list(c) for c in A]) as s: assert s.solve()
            with Solver(name="cadical153", bootstrap_with=[list(c) for c in B]) as s: assert s.solve()
print(f"ランダム 3-CNF {tot} 個（解あり {sat}・解なし {tot - sat}）：F と A∧B の充足可能性の食い違い {bad}。A 単独・B 単独は全部充足可能")
