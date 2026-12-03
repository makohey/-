import random, time, io, contextlib, sys
sys.setrecursionlimit(100000)
with contextlib.redirect_stdout(io.StringIO()):
    from m03 import rand3, solve as truth

PARTS={"A":"unit propagation","B":"pure literal elimination","C":"learn conflict clauses (decision learning)",
       "D":"restarts","E":"dynamic variable choice (most occurrences)","F":"prefer variables in shortest clauses",
       "G":"phase by occurrence (else always False)","H":"subsumption preprocessing","I":"failed-literal probing at root",
       "J":"random tie-breaking"}

class Budget(Exception): pass
def dpll_solver(F, n, on, budget=20000, seed=0):
    rng=random.Random(seed)
    clauses=[tuple(sorted(set(c),key=abs)) for c in F]
    if "H" in on:
        S=sorted(set(map(frozenset,clauses)),key=len); kept=[]
        for c in S:
            if not any(k<=c for k in kept): kept.append(c)
        clauses=[tuple(c) for c in kept]
    learned=[]; stats={"dec":0}
    def simplify(cls, assign):
        out=[]
        for c in cls:
            sat=False; rest=[]
            for l in c:
                v=assign.get(abs(l))
                if v is None: rest.append(l)
                elif v==(l>0): sat=True; break
            if sat: continue
            if not rest: return None
            out.append(rest)
        return out
    def propagate(assign):
        while True:
            cls=simplify(clauses+learned, assign)
            if cls is None: return None
            if "A" in on:
                units=[c[0] for c in cls if len(c)==1]
                if units:
                    for l in units:
                        if assign.get(abs(l),l>0)!=(l>0): return None
                        assign[abs(l)]=l>0
                    continue
            if "B" in on:
                lits={l for c in cls for l in c}; pure=[l for l in lits if -l not in lits]
                if pure:
                    for l in pure: assign[abs(l)]=l>0
                    continue
            return cls
    def choose(cls, assign):
        free=[v for v in range(1,n+1) if v not in assign]
        if not free: return None
        if "E" in on or "F" in on:
            cnt={}
            minlen=min(len(c) for c in cls) if cls else 0
            for c in cls:
                if "F" in on and len(c)!=minlen: continue
                for l in c: cnt[abs(l)]=cnt.get(abs(l),0)+1
            cand=[v for v in free if v in cnt] or free
            best=max(cnt.get(v,0) for v in cand)
            cand=[v for v in cand if cnt.get(v,0)==best]
        else:
            cand=[free[0]]
        v=rng.choice(cand) if "J" in on else cand[0]
        if "G" in on:
            p=sum(1 for c in cls for l in c if l==v); q=sum(1 for c in cls for l in c if l==-v)
            return v, p>=q
        return v, False
    def search(assign, decisions):
        cls=propagate(assign)
        if cls is None:
            if "C" in on and decisions: learned.append(tuple(-d for d in decisions))
            return False
        if not cls: return True
        stats["dec"]+=1
        if stats["dec"]>budget: raise Budget
        ch=choose(cls,assign)
        if ch is None: return True
        v,ph=ch
        for val in (ph, not ph):
            a=dict(assign); a[v]=val
            lit=v if val else -v
            if search(a, decisions+[lit]): return True
            if "D" in on and stats["dec"]>restart_at[0]: raise Restart
        return False
    class Restart(Exception): pass
    root={}
    if "I" in on:
        changed=True
        while changed:
            changed=False
            for v in range(1,n+1):
                if v in root: continue
                for val in (True,False):
                    a=dict(root); a[v]=val
                    if propagate(a) is None:
                        root[v]=not val; changed=True
                        if propagate(dict(root)) is None: return False, stats["dec"]
                        break
    luby=[1,1,2,1,1,2,4,1,1,2,1,1,2,4,8]; k=0
    while True:
        restart_at=[stats["dec"]+50*luby[min(k,len(luby)-1)]]; k+=1
        try:
            return search(dict(root),[]), stats["dec"]
        except Restart:
            continue

def benchmark(on, insts, budget=20000):
    total=0
    for F,n,t in insts:
        try:
            r,d=dpll_solver(F,n,on,budget=budget)
        except Budget:
            return None
        if r!=t: return "WRONG"
        total+=d
    return total

if __name__=="__main__":
    rng=random.Random(20261129)
    insts=[]
    for n in [30,35,40]:
        for _ in range(6):
            F=rand3(n,round(4.26*n),rng); insts.append((F,n,truth(F)))
    print("benchmark: 18 random 3-CNF (n=30,35,40, density 4.26), SAT:",sum(t for *_,t in insts))
    allparts=set(PARTS)
    t=time.time(); base=benchmark(allparts,insts); print("all 10 parts ON: total decisions", base, f"({time.time()-t:.1f}s)")
    thr=2*base
    print("collapse = wrong answer, budget exceeded, or total decisions > 2x baseline =", thr)
    for trial in range(3):
        order=list(PARTS); random.Random(trial).shuffle(order)
        cur=set(allparts); removed=[]; fixed=[]; log=[]
        for p in order:
            test=cur-{p}; r=benchmark(test,insts)
            collapse = r is None or r=="WRONG" or r>thr
            log.append(f"{p}:{'collapse' if collapse else 'ok'}({r})")
            if collapse: fixed.append(p)
            else: cur=test; removed.append(p)
        print(f"\norder {''.join(order)}")
        print("  ", " ".join(log))
        print("  removed:", removed, " fixed (load-bearing):", fixed, " final decisions:", benchmark(cur,insts))
