# Restored verbatim (functions used here) from the Notion page 「ルミ｜書き方を変えても偶奇の関係を拾えるか？」
import itertools, time, json, sys
from pysat.solvers import Solver

N = 7; Z = 7
NAMES = {1: "x1", 2: "x2", 3: "x3", 4: "x4", 5: "x5", 6: "y", 7: "z"}
COST = {}
def tick(k, n=1): COST[k] = COST.get(k, 0) + n

def all_bits(k): return list(itertools.product((0, 1), repeat=k))
def xor_cnf(vars_, rhs):
    return [frozenset(-v if bit else v for v, bit in zip(vars_, a))
            for a in all_bits(len(vars_)) if sum(a) % 2 != rhs]

def models(F):
    out = []
    for bits in all_bits(N):
        if all(any((bits[abs(l) - 1] == 1) == (l > 0) for l in c) for c in F): out.append(bits)
    return out
def implied_xor_bf(F, x, mods):
    return all(sum(m[v - 1] for v in x[0]) % 2 == x[1] for m in mods)

def unit_conflict(F, assumption, key):
    val = {}
    for l in assumption:
        if val.get(abs(l), l > 0) != (l > 0): return True
        val[abs(l)] = l > 0
    changed = True
    while changed:
        changed = False
        for c in F:
            unassigned = None; nun = 0; sat = False
            for l in c:
                tick(key)
                v = val.get(abs(l))
                if v is None: nun += 1; unassigned = l
                elif v == (l > 0): sat = True; break
            if sat: continue
            if nun == 0: return True
            if nun == 1:
                val[abs(unassigned)] = unassigned > 0; changed = True
    return False

def required_clauses(vs, rhs):
    return [frozenset(-v if bit else v for v, bit in zip(vs, a)) for a in all_bits(len(vs)) if sum(a) % 2 != rhs]

def m0(F, key="拾う"):
    groups = {}
    for c in F:
        tick(key, len(c))
        vs = tuple(sorted(abs(l) for l in c))
        neg = sum(1 for l in c if l < 0) % 2
        groups.setdefault((vs, neg), set()).add(c)
    out = set()
    for (vs, neg), cs in groups.items():
        tick(key, len(cs))
        if len(vs) >= 2 and len(cs) == 2 ** (len(vs) - 1):
            out.add((frozenset(vs), 1 ^ neg))
    return out

def preprocess(F, key="拾う"):
    F = set(F)
    while True:
        before = set(F)
        changed = True
        while changed:
            changed = False
            for c1 in list(F):
                for c2 in list(F):
                    if c1 == c2 or c1 not in F or c2 not in F: continue
                    tick(key, len(c2))
                    for l in c2:
                        if -l in c1 and (c2 - {l}) <= (c1 - {-l}):
                            F.discard(c1); F.add(c1 - {-l}); changed = True; break
                    if changed: break
                if changed: break
        for c1 in sorted(F, key=len):
            if c1 not in F: continue
            for c2 in list(F):
                if c2 != c1 and c2 in F:
                    tick(key, len(c1))
                    if c1 <= c2: F.discard(c2)
        for v in sorted({abs(l) for c in F for l in c}, key=lambda v: sum(1 for c in F if v in c or -v in c)):
            pos = [c for c in F if v in c]; neg = [c for c in F if -v in c]
            tick(key, len(pos) + len(neg))
            res = set()
            for a in pos:
                for b in neg:
                    r = (a - {v}) | (b - {-v}); tick(key, len(r))
                    if not any(-l in r for l in r): res.add(frozenset(r))
            if len(res) < len(pos) + len(neg):
                for c in pos + neg: F.discard(c)
                F |= res
        if F == before: return F

def gauss(xors, key="判定"):
    xs = list(xors); rows = []
    for i, (vs, r) in enumerate(xs):
        m = 0
        for v in vs: m |= 1 << (v - 1)
        rows.append([m, r, 1 << i])
    piv = []
    for r in rows:
        r = list(r)
        for p in piv:
            tick(key)
            if r[0] & (p[0] & -p[0]): r[0] ^= p[0]; r[1] ^= p[1]; r[2] ^= p[2]; tick(key, N + 1)
        if r[0] == 0:
            if r[1] == 1: return "矛盾あり", [xs[i] for i in range(len(xs)) if r[2] >> i & 1]
            continue
        low = r[0] & -r[0]
        for p in piv:
            tick(key)
            if p[0] & low: p[0] ^= r[0]; p[1] ^= r[1]; p[2] ^= r[2]; tick(key, N + 1)
        piv.append(r)
    sol = [0] * N
    for p in piv:
        sol[(p[0] & -p[0]).bit_length() - 1] = p[1]; tick(key)
    return "矛盾なし", tuple(sol)

def verify_unsat(F, cert, key="検証"):
    Fl = list(F); lhs = frozenset(); rhs = 0
    for vs, r in cert:
        for R in required_clauses(tuple(sorted(vs)), r):
            if not (any(E <= R for E in Fl) or unit_conflict(Fl, {-l for l in R}, key)): return False
        lhs = lhs ^ vs; rhs ^= r; tick(key, N + 1)
    return len(lhs) == 0 and rhs == 1
def check_solution(F, sol, key="検証"):
    for c in F:
        ok = False
        for l in c:
            tick(key)
            if (sol[abs(l) - 1] == 1) == (l > 0): ok = True; break
        if not ok: return False
    return True

def run_solver(F, name):
    t = time.perf_counter()
    with Solver(name=name, bootstrap_with=[sorted(c) for c in F]) as s:
        r = s.solve(); st = s.accum_stats()
    return r, st, time.perf_counter() - t
