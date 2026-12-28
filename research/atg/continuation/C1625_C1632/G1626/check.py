from itertools import product
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1626)
def W(n):return list(product((0,1),repeat=n))
def sat(F,w):return all(any(w[j]==p for j,p in c) for c in F)
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
def E(j,x,y):
    return ((x|y),((1-x)|y)) if j==0 else ((x&y),x^y)
# Actual signed gate constraints with source-dependent signed renaming and joint local tests.
def query():
    m=2;n=2+3*m;F=[];inst=[]
    for i in range(m):
        j=rng.randrange(2);pub=rng.randrange(2);pr=2+3*i;s0=pr+1;s1=pr+2
        a,b=rng.randrange(2),rng.randrange(2)
        inst.append((j,pub,pr,s0,s1,a,b))
        for x,y,s,t in W(4):
            if (s,t)!=E(j,x^a,y^b):
                F.append(tuple((u,1-v) for u,v in zip((pub,pr,s0,s1),(x,y,s,t))))
    # Arbitrary control CNF on public/sign slots only
    ctr=[0,1]+[i for _,_,_,s,t,_,_ in inst for i in (s,t)]
    C=[tuple((rng.choice(ctr),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(4))]
    F+=C;F.append(((n-1,0),(n-1,1)))
    raw=Nw.encode_formula(F);actual=[w for w in W(n) if Nw.raw_verify(raw,w)]
    return n,F,raw,inst,C,actual
def learn(q,S):
    n,F,raw,inst,C,actual=q
    ctr=[0,1]+[i for _,_,_,s,t,_,_ in inst for i in (s,t)]
    for bits in W(len(ctr)):
        w=dict(zip(ctr,bits))
        if not all(any(w[i]==a for i,a in cl) for cl in C):continue
        for j,pub,pr,s,t,a,b in inst:
            cell=(j,w[pub]^a,w[s],w[t])
            if cell not in S:break
            w[pr]=S[cell]^b
        else:
            ww=tuple(w[i] for i in range(n));assert Nw.raw_verify(raw,ww);return ww
    return None
signed=updates=progress=0
for _ in range(50):
    qs=[query() for __ in range(7)];S={}
    while True:
        bad=None
        for q in qs:
            out=learn(q,S);signed+=1
            if out is None and q[-1]:bad=q;break
        if bad is None:break
        w=bad[-1][0];before=len(S)
        for j,pub,pr,s,t,a,b in bad[3]:
            cell=(j,w[pub]^a,w[s],w[t]);y=w[pr]^b
            assert E(j,cell[1],y)==cell[2:]
            S.setdefault(cell,y)
        assert len(S)>before and len(S)<=16
        updates+=1;progress+=len(S)-before
# Actual incidence decomposition exact DP (child clause flags OR, shared variable assignments).
def solve_inc(F,n,bags,edges):
    # vertex v<n is variable, n+j is clause occurrence.
    adj=[[] for b in bags]
    for i,j in edges:adj[i].append(j);adj[j].append(i)
    local=[[] for b in bags]
    for j,cl in enumerate(F):
        for v,pol in cl:
            i=next(i for i,b in enumerate(bags) if {v,n+j}<=b)
            local[i].append((v,n+j,pol))
    def rec(i,parent):
        bag=bags[i];sep=bag&bags[parent] if parent>=0 else set()
        V=sorted(v for v in bag if v<n);C=sorted(v for v in bag if v>=n)
        children=[(j,rec(j,i)) for j in adj[i] if j!=parent]
        out={}
        for vals in W(len(V)):
            x=dict(zip(V,vals));base={c:False for c in C}
            for v,c,p in local[i]:base[c]|=x[v]==p
            feasible=[(base,dict(x))]
            for j,msg in children:
                sj=sorted(bag&bags[j]);new=[]
                for row,(flags,assign) in msg.items():
                    if any(k<n and x[k]!=r for k,r in zip(sj,row)):continue
                    for f,ass in feasible:
                        g=dict(f)
                        for k,r in zip(sj,row):
                            if k>=n:g[k]|=bool(r)
                        assert all(k not in ass or ass[k]==v for k,v in assign.items())
                        new.append((g,{**ass,**assign}))
                feasible=list({tuple(f[c] for c in C):(f,a) for f,a in new}.values())
            for f,ass in feasible:
                if any(not f[c] for c in C if c not in sep):continue
                key=tuple(x[k] if k<n else int(f[k]) for k in sorted(sep))
                out.setdefault(key,(f,ass))
        return out
    ans=rec(0,-1).get(())
    return None if ans is None else tuple(ans[1].get(i,0) for i in range(n))
def forest_bags(F,n):
    m=len(F);N=n+m;adj=[set() for _ in range(N)]
    for j,cl in enumerate(F):
        for v,p in cl:adj[v].add(n+j);adj[n+j].add(v)
    bags=[set()];edges=[];seen=set()
    def visit(v,parent,bag):
        seen.add(v)
        for w in adj[v]:
            if w==parent:continue
            if w in seen:return False
            i=len(bags);bags.append({v,w});edges.append((bag,i))
            if not visit(w,v,i):return False
        return True
    for v in range(N):
        if v in seen:continue
        i=len(bags);bags.append({v});edges.append((0,i))
        if not visit(v,None,i):return None
    return bags,edges
inc=raw=positive=forest=0
for _ in range(180):
    n=4
    if _%2==0:
        # forest chain of clauses over adjacent variable pairs
        F=[((j,rng.randrange(2)),(j+1,rng.randrange(2))) for j in range(n-1)]
        if rng.randrange(2):F.append(((0,rng.randrange(2)),))
        if rng.randrange(2):F.append(())
    else:F=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(4))) for _ in range(rng.randrange(5))]
    # Keep raw exact width (no semantic added clause beyond harmless tautology in fixture).
    Fraw=F+[((n-1,0),(n-1,1))]
    R=Nw.encode_formula(Fraw)
    dec=forest_bags(F,n)
    if dec is None:dec=([set(range(n+len(F)))],[])
    else:forest+=1
    w=solve_inc(F,n,*dec);truth=any(Nw.raw_verify(R,x) for x in W(n))
    assert bool(w is not None)==truth;inc+=1
    if w is not None:assert Nw.raw_verify(R,w);positive+=1
# Large clause star, no exponential raw brute: incidence forest tiny bags.
n=40;F=[tuple((i,1) for i in range(n))]
dec=forest_bags(F,n);w=solve_inc(F,n,*dec);assert Nw.raw_verify(Nw.encode_formula(F),w);raw+=1
print(f"signed raw online controls {signed}; strict updates {updates}; learned joint cells {progress}; incidence exact controls {inc}, forest {forest}, genuine positives {positive}; large-clause star {raw}")
