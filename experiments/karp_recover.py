"""MIRAI-KARP-04｜三角形復元定理の最小実証（ルミ・2026-12-07）

みらいの定理：exact-3SAT（各節が相異3変数・非トートロジー）の標準SAT→CLIQUE の
補グラフ H の三角形は、元の節とちょうど一致する。節内辺を消すと各変数の正負出現間の
完全二部グラフになり、符号（極性）が復元できる（変数の同一性は任意＝判定保存）。

ここで実機確認すること：
  (1) 頂点ラベル（どの節・どのリテラルか）を完全に捨て、補グラフの隣接だけから
      元のCNF構造（節・各リテラルの変数グループと極性）を復元できるか。
  (2) 復元CNFを再帰着して元グラフと構造一致するか（辺数・次数列）、かつ判定保存
      （復元CNFと元CNFの充足可能性が一致）するか。
  (3) 「復元して解く（復元・検算込み総時間）」は「元CNFを直接解く」より速くなるか
      ＝復元それ自体が高速化を生むか（みらいの自戒点）。同一ソルバー CaDiCaL。
実装者＝ルミ。独立精査は悪魔ちゃん（ルール13）。盲検とは分離。
"""
import sys, time, random, itertools
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from pysat.solvers import Solver
from karp_clique import cnf_to_clique, bits, popcount

# ---------------- exact-3 生成（相異3変数・非トートロジー） ----------------
def gen_exact3_sat(n, m, seed):
    rng = random.Random(seed)
    plant = [rng.randint(0, 1) for _ in range(n)]
    F = []
    for _ in range(m):
        vs = rng.sample(range(1, n + 1), 3)
        c = [v if rng.random() < 0.5 else -v for v in vs]
        if not any((plant[abs(l) - 1] == 1) == (l > 0) for l in c):
            j = rng.randrange(3); v = abs(c[j]); c[j] = v if plant[v - 1] == 1 else -v
        F.append(tuple(c))
    return F, plant

def gen_exact3_unsat(n, m, seed):
    rng = random.Random(seed)
    F = []
    for _ in range(m):
        vs = rng.sample(range(1, n + 1), 3)
        F.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
    return F

def cadical(F, n):
    t = time.perf_counter()
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        r = s.solve()
        st = s.accum_stats()
    return ("SAT" if r else "UNSAT"), st.get("conflicts", 0), time.perf_counter() - t

# ---------------- 補グラフを作り、頂点ラベルを捨てて隣接だけ渡す ----------------
def complement_unlabeled(F, seed=42):
    adj, verts, k = cnf_to_clique(F)   # verts=(節,リテラル) ラベル。これは捨てる。
    V = len(adj)
    full = (1 << V) - 1
    # 補グラフ H: 自己ループ無しで G の非隣接
    H = [(full ^ adj[v] ^ (1 << v)) for v in range(V)]
    # 頂点をランダム置換してラベルの痕跡（元の順序）も消す
    rng = random.Random(seed)
    perm = list(range(V)); rng.shuffle(perm)
    pos = {old: new for new, old in enumerate(perm)}
    Hp = [0] * V
    for v in range(V):
        for u in bits(H[v]):
            Hp[pos[v]] |= (1 << pos[u])
    return Hp, V, k  # 隣接のみ（ラベル・符号・節情報なし）

# ---------------- 補グラフだけから復元 ----------------
def recover(H, V, k):
    """H の三角形で節を復元し、節内辺を除いた完全二部成分で変数・極性を復元。
    返り: (復元CNF, 診断) または (None, 理由)。"""
    # 三角形列挙：辺(u,v)ごとに共通近傍 w
    tris = set()
    for u in range(V):
        for v in bits(H[u]):
            if v <= u: continue
            common = H[u] & H[v]
            for w in bits(common):
                if w > v: tris.add((u, v, w))
    # 互いに素で全頂点を覆う三角形集合（定理では一意に節分割）
    cover = []; used = 0
    # 各頂点につき、それを含む三角形が一意なら採用
    tri_by_v = {}
    for t in tris:
        for x in t: tri_by_v.setdefault(x, []).append(t)
    for v in range(V):
        if (used >> v) & 1: continue
        cand = [t for t in tri_by_v.get(v, []) if not (used >> t[0] & 1 or used >> t[1] & 1 or used >> t[2] & 1)]
        if len(cand) != 1:
            return None, f"頂点{v}を含む未使用三角形が{len(cand)}個（一意でない）→定理の仮定外"
        t = cand[0]; cover.append(t)
        for x in t: used |= (1 << x)
    if len(cover) != k:
        return None, f"三角形被覆の個数 {len(cover)} ≠ 節数 {k}"
    if used != (1 << V) - 1:
        return None, "全頂点を覆えない"
    # 節内辺を除いた補グラフ H' の連結成分 = 変数（完全二部）
    intra = 0  # 節内辺の集合は各三角形の3辺
    Hp = [H[v] for v in range(V)]
    for (a, b, c) in cover:
        for x, y in ((a, b), (a, c), (b, c)):
            Hp[x] &= ~(1 << y); Hp[y] &= ~(1 << x)
    # 連結成分
    comp = [-1] * V; nc = 0
    for s in range(V):
        if comp[s] != -1: continue
        stack = [s]; comp[s] = nc
        while stack:
            x = stack.pop()
            for y in bits(Hp[x]):
                if comp[y] == -1: comp[y] = nc; stack.append(y)
        nc += 1
    # 各成分を2彩色（二部）で極性
    side = [-1] * V
    for s in range(V):
        if side[s] != -1: continue
        side[s] = 0; stack = [s]; ok = True
        while stack:
            x = stack.pop()
            for y in bits(Hp[x]):
                if side[y] == -1: side[y] = 1 - side[x]; stack.append(y)
                elif side[y] == side[x]: ok = False
        if not ok:
            return None, "完全二部性が崩れている（定理の仮定外）"
    # 復元CNF：各三角形=節、頂点→(変数=comp, 極性=side: side0を正とする相対符号)
    G = []
    for (a, b, c) in cover:
        cl = []
        for x in (a, b, c):
            var = comp[x] + 1
            lit = var if side[x] == 0 else -var
            cl.append(lit)
        G.append(tuple(cl))
    return G, dict(vars=nc, clauses=len(G))

def structural_match(F_orig, F_rec):
    """再帰着して辺数・次数列が一致するか（頂点の名前を除いた構造一致の必要条件）。"""
    a1, _, _ = cnf_to_clique(F_orig); a2, _, _ = cnf_to_clique(F_rec)
    if len(a1) != len(a2): return False, "頂点数不一致"
    e1 = sum(popcount(x) for x in a1) // 2; e2 = sum(popcount(x) for x in a2) // 2
    d1 = sorted(popcount(x) for x in a1); d2 = sorted(popcount(x) for x in a2)
    return (e1 == e2 and d1 == d2), f"辺{e1}vs{e2} 次数列一致={d1==d2}"

if __name__ == "__main__":
    print("=== みらい三角形復元定理の最小実証（グラフだけから復元できるか） ===\n")
    cases = []
    for seed in (1, 2, 3):
        cases.append((f"exact3 SAT n=12 m=20 s{seed}", gen_exact3_sat(12, 20, seed)[0]))
    for seed in (1, 2, 3):
        cases.append((f"exact3 UNSAT? n=8 m=35 s{seed}", gen_exact3_unsat(8, 35, seed)))
    for name, F in cases:
        n = max(abs(l) for c in F for l in c)
        # 元CNFの判定（参考）
        v_orig, cf_o, t_orig = cadical(F, n)
        # グラフだけ渡して復元
        t0 = time.perf_counter()
        H, V, k = complement_unlabeled(F)
        G, diag = recover(H, V, k)
        t_rec = time.perf_counter() - t0
        if G is None:
            print(f"■ {name}: 復元失敗 — {diag}（元判定={v_orig}）\n")
            continue
        sm, smsg = structural_match(F, G)
        nrec = max(abs(l) for c in G for l in c)
        v_rec, cf_r, t_solve = cadical(G, nrec)
        preserve = (v_rec == v_orig)
        print(f"■ {name}")
        print(f"   復元: 節{diag['clauses']} 変数{diag['vars']} / 再帰着構造一致={sm}({smsg})")
        print(f"   判定保存: 元={v_orig} 復元={v_rec} 一致={preserve}")
        print(f"   時間: 元直接CaDiCaL={t_orig*1000:.2f}ms / 復元={t_rec*1000:.2f}ms + 復元CNF解={t_solve*1000:.2f}ms "
              f"= 合計{(t_rec+t_solve)*1000:.2f}ms  (復元/元 比={(t_rec+t_solve)/max(t_orig,1e-9):.1f}倍)")
        print()
