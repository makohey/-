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
