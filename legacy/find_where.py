# Restored verbatim (candidate functions) from the Notion page 「ルミ｜手がかりが全部消えたら、どこを探す？」
from recover_parity import tick, COST, required_clauses, unit_conflict

def cand_m3(F, key="候補探し", kmax=4):
    out = []; seen = set()
    for base in F:
        tick(key, len(base))
        k = len(base)
        if k < 2 or k > kmax: continue
        vs = frozenset(abs(l) for l in base); neg = sum(1 for l in base if l < 0) % 2
        x = (vs, 1 ^ neg)
        if x not in seen: seen.add(x); out.append(x)
    return out

def cand_pair(F, key="候補探し"):
    idx = {}
    for c in F:
        for l in c:
            tick(key, len(c))
            idx.setdefault((c - {l}, abs(l)), set()).add(l > 0)
    out = []; seen = set()
    for (rest, v), signs in idx.items():
        tick(key)
        if len(signs) == 2 and len(rest) >= 2:
            x = (frozenset(abs(l) for l in rest), 1 ^ (sum(1 for l in rest if l < 0) % 2))
            if x not in seen: seen.add(x); out.append(x)
    return out

def confirm(F, x, key="候補確認"):
    vs = tuple(sorted(x[0])); Fl = list(F)
    for R in required_clauses(vs, x[1]):
        if any((tick(key, len(E)) or True) and E <= R for E in Fl): continue
        if unit_conflict(Fl, {-l for l in R}, key): continue
        return False
    return True

def by_candidates(gen):
    def run(F):
        cands = gen(F)
        ok = [x for x in cands if confirm(F, x)]
        return set(ok), cands
    return run
