"""recover_parity.preprocess と同じ手順に、(1) 導出の記録 (2) 変数消去で消した節の保存（解の復元用）だけを足したもの。"""
from recover_parity import tick
def preprocess_log(F, key="拾う"):
    F = set(F); log = []; elim = []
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
                            new = c1 - {-l}; log.append((c1, c2, new))
                            F.discard(c1); F.add(new); changed = True; break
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
            res = {}; 
            for a in pos:
                for b in neg:
                    r = (a - {v}) | (b - {-v}); tick(key, len(r))
                    if not any(-l in r for l in r): res.setdefault(frozenset(r), (a, b))
            if len(res) < len(pos) + len(neg):
                for c in pos + neg: F.discard(c)
                for r, (a, b) in res.items(): log.append((a, b, r))
                elim.append((v, pos + neg))
                F |= set(res)
        if F == before: return F, log, elim

def verify_log(F0, log, key="検証"):
    """各導出が、元の節かそれまでに導出した節の2本からの解消（resolution）になっているかを確かめ、空節に届くか"""
    have = set(F0)
    for a, b, r in log:
        tick(key, len(a) + len(b))
        if a not in have or b not in have: return False
        piv = [l for l in a if -l in b]
        if len(piv) != 1: return False
        l = piv[0]
        if r != (a - {l}) | (b - {-l}): return False
        have.add(r)
    return frozenset() in have

def reconstruct(elim, n=7):
    val = {v: False for v in range(1, n + 1)}
    for v, cls in reversed(elim):
        val[v] = False
        if not all(any(val[abs(l)] == (l > 0) for l in c) for c in cls): val[v] = True
    return tuple(int(val[v]) for v in range(1, n + 1))
