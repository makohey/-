"""研究所の共通実験台：土台（費用の数え方、正解、検証、番号の入れ替え）。

式 F は「節のリスト」。節はリテラル（正負の整数）の frozenset。変数は 1..n。
"""
import itertools, random, time
try:
    from pysat.solvers import Solver   # 無くても構造の席は動く（丸テーブルの部品なし版）
except ImportError:
    Solver = None


class Cost:
    """費用を分類ごとに数える。cost.tick("候補探し", 3) のように使う。"""
    def __init__(self):
        self.c = {}
        self.t0 = time.perf_counter()

    def tick(self, key, n=1):
        self.c[key] = self.c.get(key, 0) + n

    def total(self):
        return sum(self.c.values())

    def seconds(self):
        return time.perf_counter() - self.t0


def as_formula(clauses):
    return [frozenset(c) for c in clauses]


def nvars(F):
    return max((abs(l) for c in F for l in c), default=0)


def satisfies(F, assign):
    """assign: 1..n の値を並べた tuple（0/1）か、変数→bool の dict"""
    get = (lambda v: assign[v - 1] == 1) if isinstance(assign, (tuple, list)) else (lambda v: bool(assign.get(v, False)))
    return all(any(get(abs(l)) == (l > 0) for l in c) for c in F)


def truth(F, n=None):
    """正解。n≦16 なら全列挙、それより大きければ minisat22。評価のときだけ使う。"""
    n = n or nvars(F)
    if n <= 16 or Solver is None:
        if n > 24:
            raise RuntimeError("python-sat が無いので、変数25個以上の正解は出せない")
        return any(satisfies(F, bits) for bits in itertools.product((0, 1), repeat=n))
    with Solver(name="minisat22", bootstrap_with=[sorted(c) for c in F]) as s:
        return s.solve()


def relabel(F, n, rng):
    """変数番号と節の順番を入れ替える（初見扱いにはしない。シャッフル対照用）"""
    perm = list(range(1, n + 1)); rng.shuffle(perm); mp = {i + 1: perm[i] for i in range(n)}
    G = [frozenset((1 if l > 0 else -1) * mp[abs(l)] for l in c) for c in F]
    rng.shuffle(G)
    return G, mp


def canon_key(F, n, max_perm_n=8):
    """番号の振り直しだけの重複を見分けるための正準形（n が小さいときだけ厳密）"""
    if n > max_perm_n:
        return None
    best = None
    for p in itertools.permutations(range(1, n + 1)):
        mp = dict(zip(range(1, n + 1), p))
        key = tuple(sorted(tuple(sorted((1 if l > 0 else -1) * mp[abs(l)] for l in c)) for c in F))
        if best is None or key < best:
            best = key
    return best


def xor_cnf(vs, rhs):
    """偶奇 x_vs の和 = rhs を CNF（2^(k-1) 本）にする"""
    out = []
    for a in itertools.product((0, 1), repeat=len(vs)):
        if sum(a) % 2 != rhs:
            out.append(frozenset(-v if bit else v for v, bit in zip(vs, a)))
    return out


def unit_propagate(F, assign, cost=None, key="単位伝播"):
    """assign（変数→bool）から単位伝播。矛盾なら None、そうでなければ広げた dict"""
    val = dict(assign); changed = True
    while changed:
        changed = False
        for c in F:
            un = None; nun = 0; sat = False
            for l in c:
                if cost: cost.tick(key)
                v = val.get(abs(l))
                if v is None: nun += 1; un = l
                elif v == (l > 0): sat = True; break
            if sat: continue
            if nun == 0: return None
            if nun == 1: val[abs(un)] = un > 0; changed = True
    return val
