# 悪魔ちゃん Sweep.lean の有限の主張を、Python で式を偶奇の定義から作り直して独立に数え直す
import itertools
def par_cnf(vs, r):  # 偶奇 XOR(vs)=r を満たす割り当てだけ残す CNF（各ビット列を禁止）
    out=[]
    for bits in itertools.product([0,1],repeat=len(vs)):
        if sum(bits)%2!=r: out.append([(v, 1-b) for v,b in zip(vs,bits)])  # (変数, 正?) で b=0 なら正リテラル
    return out
def ev(m,f): return all(any(((m>>v)&1)==s for v,s in c) for c in f)
def sols(n,f): return [m for m in range(2**n) if ev(m,f)]
def pat(m,S): return sum(((m>>v)&1)<<j for j,v in enumerate(S))
def projSet(n,f,S): return sorted(set(pat(m,S) for m in sols(n,f)))
def projMul(n,f,S): return sorted(pat(m,S) for m in sols(n,f))
def subsets(vs): return [list(c) for k in range(len(vs)+1) for c in itertools.combinations(vs,k)]
def obsEq(n,J0,J1,vs,k): return all(len(S)>k or (projSet(n,J0,S)==projSet(n,J1,S) and projMul(n,J0,S)==projMul(n,J1,S)) for S in subsets(vs))
def obsDiff(n,pairs,vs,k): return sum(1 for J0,J1 in pairs for S in subsets(vs) if len(S)<=k and projSet(n,J0,S)!=projSet(n,J1,S))
res=[]
def chk(name,cond): res.append((name,cond)); print(("一致 " if cond else "不一致 ")+name)
E1=par_cnf([0,1,2],0); O1=par_cnf([0,1,2],1); O1s=par_cnf([3,4,5],1)
chk("R1 E/O 解の数 4・4、EE 4、EO 0", (len(sols(3,E1)),len(sols(3,O1)),len(sols(3,E1+E1)),len(sols(3,E1+O1)))==(4,4,4,0))
chk("R1 真部分射影は重み込みで一致", all(len(S)==3 or (projSet(3,E1,S)==projSet(3,O1,S) and projMul(3,E1,S)==projMul(3,O1,S)) for S in subsets([0,1,2])))
chk("R1 変数を分けると (E,O) は 16 解", len(sols(6,E1+O1s))==16)
A=par_cnf([0,1,2],0); B=par_cnf([2,3,4],0); C0=par_cnf([0,1,3,4],0); C1=par_cnf([0,1,3,4],1); V5=list(range(5))
chk("R2 解の数 8・0", (len(sols(5,A+B+C0)),len(sols(5,A+B+C1)))==(8,0))
chk("R2 3ブロック結合は2座標までで割れる", obsEq(5,A+B+C0,A+B+C1,V5,2) is False)
chk("R2 C・A∧C・B∧C は2座標まで全観測一致", all(obsEq(5,x+C0,x+C1,V5,2) for x in ([],A,B)))
chk("R2 3座標で食い違いはちょうど2つ", obsDiff(5,[(C0,C1),(A+C0,A+C1),(B+C0,B+C1)],V5,3)==2)
chk("R2 漏れ (A∧C,{x3,x4,x5}) と (B∧C,{x1,x2,x3})", projSet(5,A+C0,[2,3,4])!=projSet(5,A+C1,[2,3,4]) and projSet(5,B+C0,[0,1,2])!=projSet(5,B+C1,[0,1,2]))
P12=par_cnf([0,1,5],0); P14=par_cnf([0,3,5],0); P15=par_cnf([0,4,5],0)
Q45=[par_cnf([3,4,5],b) for b in (0,1)]; Q25=[par_cnf([1,4,5],b) for b in (0,1)]; Q24=[par_cnf([1,3,5],b) for b in (0,1)]
CP={12:[P12+q for q in Q45],14:[P14+q for q in Q25],15:[P15+q for q in Q24]}
chk("R3 3分割とも x 射影を保存", all(projSet(6,A+B+CP[s][b],V5)==projSet(5,A+B+(C0,C1)[b],V5) for s in CP for b in (0,1)))
chk("R3 12|45 は {x3,y} で漏れる（B∧Q だけでも）", projSet(6,B+CP[12][0],[2,5])!=projSet(6,B+CP[12][1],[2,5]) and projSet(6,B+Q45[0],[2,5])!=projSet(6,B+Q45[1],[2,5]))
chk("R3 14|25・15|24 は2座標まで全観測一致", all(obsEq(6,x+CP[s][0],x+CP[s][1],list(range(6)),2) for s in (14,15) for x in ([],A,B)))
WA=par_cnf([0,1,2,3],0); WB=par_cnf([3,4,5,6],0); WC0=par_cnf([0,1,2,4,5,6],0); WC1=par_cnf([0,1,2,4,5,6],1); V7=list(range(7))
chk("窓4系 解の数 32・0", (len(sols(7,WA+WB+WC0)),len(sols(7,WA+WB+WC1)))==(32,0))
chk("窓4系 3座標まで一致", all(obsEq(7,x+WC0,x+WC1,V7,3) for x in ([],WA,WB)))
chk("窓4系 4座標で2か所漏れる", projSet(7,WA+WC0,[3,4,5,6])!=projSet(7,WA+WC1,[3,4,5,6]) and projSet(7,WB+WC0,[0,1,2,3])!=projSet(7,WB+WC1,[0,1,2,3]))
chk("窓4系 4座標での食い違いはちょうど2つ", obsDiff(7,[(WC0,WC1),(WA+WC0,WA+WC1),(WB+WC0,WB+WC1)],V7,4)==2)
chk("偶奇回復ペア A∧B 8解・B4 の偶奇系 8解", len(sols(5,par_cnf([0,1,2],0)+par_cnf([2,3,4],0)))==8 and len(sols(5,par_cnf([0,2,3],1)+par_cnf([1,3,4],0)))==8)
chk("解 27 は (1,1,0,1,1) で A∧B を満たす", ev(27,par_cnf([0,1,2],0)+par_cnf([2,3,4],0)) and [(27>>i)&1 for i in range(5)]==[1,1,0,1,1])
E4=par_cnf([0,1,2,3],0)
chk("性質1 偶奇集合の真部分射影は全射（n=3,4）", all(len(S)==n or projSet(n,f,S)==list(range(2**len(S))) for n,f in ((3,E1),(4,E4)) for S in subsets(list(range(n)))))
heavy=[m for m in range(8) if bin(m).count('1')>=2]; light=[m for m in range(8) if m not in heavy]
aff=lambda a,c,m: (bin(a&m).count('1')%2)^c
chk("性質2 重さ≤1/≥2 を分ける非定数アフィン関数なし", not any(all(aff(a,c,m)==t for m in light) and all(aff(a,c,m)==1-t for m in heavy) for a in range(1,8) for c in (0,1) for t in (0,1)))
q=lambda m: ((m&1)&(m>>1&1))^((m>>1&1)&(m>>2&1))^((m>>2&1)&(m&1))
chk("性質2 xy⊕yz⊕zx は分離する", all(q(m)==0 for m in light) and all(q(m)==1 for m in heavy))
def dist(n):
    d={}
    for F in range(2**(2**n)):
        k=sum(all(((F>>(x^(1<<i)))&1)==1-((F>>x)&1) for x in range(2**n)) for i in range(n)); d[k]=d.get(k,0)+1
    return [d.get(k,0) for k in range(n+1)]
chk("性質3 n=2 (10,4,2)・n=3 (218,30,6,2)", dist(2)==[10,4,2] and dist(3)==[218,30,6,2])
chk("性質3 まとめて隠す n=3 {0,1} は 196", sum(all(len({(F>>(b*4+t))&1 for t in range(4)})==2 for b in range(2)) for F in range(256))==196)
def shift(n,dirs):
    return sum(all(((F>>(x^a))&1)==(((F>>x)&1)^c) for a,c in dirs for x in range(2**n)) for F in range(2**(2**n)))
chk("性質4 n=2 各方向・ラベルで4個、n=3 独立2方向で4個", all(shift(2,[(a,c)])==4 for a in (1,2,3) for c in (0,1)) and all(shift(3,[(1,c1),(2,c2)])==4 for c1 in (0,1) for c2 in (0,1)))
chk("候補① 3変数の節は8通りの付け替えのうちちょうど4つで Horn", all(sum(sum(((p>>i)&1)^((s>>i)&1) for i in range(3))<=1 for s in range(8))==4 for p in range(8)))
print(f"\n{sum(c for _,c in res)}/{len(res)} 一致")
