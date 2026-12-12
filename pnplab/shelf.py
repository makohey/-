"""問題の棚。小さい基準例から、普通のソルバーが苦しむと知られている族まで。

どれも (名前, F, n, 情報 dict) を返す。正解はここでは計算しない（評価のときに core.truth で出す）。
"""
import itertools, random
from .core import xor_cnf, as_formula


def fifteen_d_cross(split=((1, 4), (2, 5)), b=0):
    """15-D 交差分割。A: x1⊕x2⊕x3=0, B: x3⊕x4⊕x5=0, 左: xa⊕xb⊕y=0, 右: xc⊕xd⊕y=b（y=6）。b=1 で解なし。"""
    (a1, a2), (c1, c2) = split
    F = xor_cnf((1, 2, 3), 0) + xor_cnf((3, 4, 5), 0) + xor_cnf((a1, a2, 6), 0) + xor_cnf((c1, c2, 6), b)
    return (f"15-D交差 {a1}{a2}|{c1}{c2} b={b}", F, 6, {"family": "15-D"})


def akuma_pair(sat=True, stage=0):
    """悪魔ちゃんの反例。A,B の偶奇8節＋殺し節（7本なら解あり、8本なら解なし）。
    stage=1,2 は偶奇の8節だけを z(6), w(7) で一段・二段に割る。"""
    par = xor_cnf((1, 2, 3), 0) + xor_cnf((3, 4, 5), 0)
    sols = [s for s in itertools.product((0, 1), repeat=5) if (s[0] ^ s[1] ^ s[2]) == 0 and (s[2] ^ s[3] ^ s[4]) == 0]
    kills = [frozenset(-(i + 1) if s[i] else (i + 1) for i in range(5)) for s in sols if not sat or s != (1, 1, 0, 1, 1)]
    out = []
    for D in par:
        if stage == 0: out.append(D)
        elif stage == 1: out += [D | {6}, D | {-6}]
        else: out += [D | {a * 6, b * 7} for a in (1, -1) for b in (1, -1)]
    return (f"悪魔ちゃん{'SAT' if sat else 'UNSAT'} {stage}段", out + kills, 7, {"family": "akuma"})


def php(holes):
    """鳩の巣（holes+1 羽、holes 巣）。必ず解なし。普通の解消法では指数的に長い証明が要る（Haken）。"""
    P = holes + 1
    v = lambda p, h: 1 + p * holes + h
    F = [frozenset(v(p, h) for h in range(holes)) for p in range(P)]
    for h in range(holes):
        for p, q in itertools.combinations(range(P), 2):
            F.append(frozenset({-v(p, h), -v(q, h)}))
    return (f"鳩の巣 {P}羽{holes}巣", F, P * holes, {"family": "php"})


def random3(n, ratio, seed):
    rng = random.Random(seed)
    F = [frozenset(v if rng.random() < .5 else -v for v in rng.sample(range(1, n + 1), 3)) for _ in range(round(ratio * n))]
    return (f"ランダム3-SAT n={n} 密度{ratio} 種{seed}", F, n, {"family": "random3"})


def tseitin(vertices, seed, odd=True):
    """Tseitin 式：ランダムな3正則グラフの各辺が変数、各頂点で接する3辺の偶奇を電荷に合わせる。
    電荷の合計が奇数なら解なし。偶奇は掃き出し法で一瞬だが、普通の解消法は大きいと苦しむ（既知）。"""
    assert vertices % 2 == 0
    rng = random.Random(seed)
    while True:
        stubs = [v for v in range(vertices) for _ in range(3)]
        rng.shuffle(stubs)
        edges = [tuple(sorted(stubs[i:i + 2])) for i in range(0, len(stubs), 2)]
        if all(a != b for a, b in edges) and len(set(edges)) == len(edges):
            break
    charge = [0] * vertices
    charge[rng.randrange(vertices)] = 1 if odd else 0
    F = []
    for v in range(vertices):
        inc = [i + 1 for i, e in enumerate(edges) if v in e]
        F += xor_cnf(tuple(inc), charge[v])
    return (f"Tseitin 頂点{vertices} 種{seed}{' 奇' if odd else ' 偶'}", F, len(edges), {"family": "tseitin"})


def load_dimacs(path):
    """adversary/ に置いた DIMACS（ダイマックス）形式の初見問題を読む"""
    F = []; n = 0; cur = []
    for line in open(path):
        line = line.strip()
        if not line or line[0] in "c%": continue
        if line[0] == "p": n = int(line.split()[2]); continue
        for t in line.split():
            x = int(t)
            if x == 0: F.append(frozenset(cur)); cur = []
            else: cur.append(x)
    return (f"初見 {path.split('/')[-1]}", F, n, {"family": "adversary"})


def small_shelf():
    """すぐ回せる小さい棚"""
    out = [fifteen_d_cross(b=0), fifteen_d_cross(b=1)]
    out += [akuma_pair(s, st) for st in (0, 1, 2) for s in (True, False)]
    out += [php(h) for h in (4, 5, 6)]
    out += [random3(30, 4.26, s) for s in range(3)]
    out += [tseitin(v, 1) for v in (8, 12, 16)]
    return out


# ---------- 簡単な族と、その突然変異（逆方向探索） ----------
def _lit(v, rng): return v if rng.random() < .5 else -v

def random2(n, ratio, seed):
    rng = random.Random(seed)
    F = [frozenset(_lit(v, rng) for v in rng.sample(range(1, n + 1), 2)) for _ in range(round(ratio * n))]
    return (f"2-SAT n={n} 密度{ratio} 種{seed}", F, n, {"family": "2sat"})

def random_horn(n, ratio, seed, nonhorn=0.0):
    """幅1〜3の節。単位節は正（事実）、それ以外は正リテラル1個以下（規則・禁止）。
    nonhorn の割合だけ、正リテラル2個の節（Horn でない節）に変える＝突然変異。"""
    rng = random.Random(seed); F = []
    for _ in range(round(ratio * n)):
        w = rng.choice((1, 2, 2, 3, 3, 3)); vs = rng.sample(range(1, n + 1), w)
        if w == 1: F.append(frozenset({vs[0]})); continue
        if rng.random() < nonhorn: F.append(frozenset([vs[0], vs[1]] + [-v for v in vs[2:]])); continue
        head = rng.random() < 0.7
        F.append(frozenset(([vs[0]] if head else [-vs[0]]) + [-v for v in vs[1:]]))
    return (f"Horn n={n} 密度{ratio} 種{seed} 非Horn{nonhorn}", F, n, {"family": "horn"})

def random_xorsat(n, ratio, seed, orfrac=0.0):
    """3変数の偶奇式を ratio*n 本（CNF で各4節）。orfrac の割合だけ、偶奇式の代わりに普通の3節を置く＝突然変異。"""
    rng = random.Random(seed); F = []
    for _ in range(round(ratio * n)):
        vs = rng.sample(range(1, n + 1), 3)
        if rng.random() < orfrac: F.append(frozenset(_lit(v, rng) for v in vs))
        else: F += xor_cnf(tuple(vs), rng.randint(0, 1))
    return (f"XOR-SAT n={n} 密度{ratio} 種{seed} 普通節{orfrac}", F, n, {"family": "xorsat"})

def two_plus_p(n, ratio, p, seed):
    """(2+p)-SAT：節の割合 p を3節、残りを2節にする（Monasson ら）。p=0 が 2-SAT。"""
    rng = random.Random(seed); F = []
    for _ in range(round(ratio * n)):
        w = 3 if rng.random() < p else 2
        F.append(frozenset(_lit(v, rng) for v in rng.sample(range(1, n + 1), w)))
    return (f"(2+p)-SAT n={n} 密度{ratio} p={p} 種{seed}", F, n, {"family": "2+p"})

def php_mut(holes, drop=0, noise=0, seed=0):
    """鳩の巣の突然変異：「2羽同時は禁止」の節を drop 本抜く／ランダムな3節を noise 本足す"""
    name, F, n, info = php(holes); rng = random.Random(seed)
    neg = [c for c in F if all(l < 0 for l in c)]
    for c in rng.sample(neg, drop): F.remove(c)
    F += [frozenset(_lit(v, rng) for v in rng.sample(range(1, n + 1), 3)) for _ in range(noise)]
    return (f"{name} 禁止節-{drop} 雑音+{noise}", F, n, {"family": "php"})


def mix_relay(h):
    """混合リレー（ルミ 2026-12-09 karp_roundtable より移設）：PHP(h,h)＋存在フラグge付き追加鳩＋
    偶奇ブロック（ge=1 を GF(2) でだけ強制）。全体は解なし。偶奇→数え上げの往復で初めて落ちる。"""
    def p(i, j): return i * h + j + 1
    base = h * h
    def g(j): return base + j + 1
    ge = base + h + 1
    a, b = base + h + 2, base + h + 3
    F = []
    for i in range(h):
        F.append(frozenset(p(i, j) for j in range(h)))
    for j in range(h):
        for i1 in range(h):
            for i2 in range(i1 + 1, h):
                F.append(frozenset((-p(i1, j), -p(i2, j))))
    F.append(frozenset((-ge,) + tuple(g(j) for j in range(h))))
    for j in range(h):
        for i in range(h):
            F.append(frozenset((-g(j), -p(i, j))))
        for j2 in range(j + 1, h):
            F.append(frozenset((-g(j), -g(j2))))
    F += xor_cnf([ge, a, b], 1)
    F += xor_cnf([a, b], 0)
    return (f"混合リレー h={h}", F, base + h + 3, {"family": "mix_relay"})


def mirai_xor(m):
    """みらいの大域XOR（共鳴v2の破壊対象・2026-12-10より移設）：2m変数、各組(a_i,b_i)の和が1、
    全体偶奇=0 と 全体偶奇=1 を両方課す → 解なし。偶奇は2^(m-1)節に完全展開。"""
    F = []; av = []
    for i in range(m):
        a, b = 2 * i + 1, 2 * i + 2; av.append(a)
        F += [frozenset((a, b)), frozenset((-a, -b))]
    F += xor_cnf(av, 0)
    F += xor_cnf(av, 1)
    return (f"みらいの大域XOR m={m}", F, 2 * m, {"family": "mirai_xor"})
