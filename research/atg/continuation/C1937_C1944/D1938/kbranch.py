"""Actual raw CNF long-clause branch reduction. Finite brute oracle for k-SAT controls only."""
from pathlib import Path
from itertools import product
import importlib.util,sys,random,math
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)

def simplify(C,pins):
    out=[]
    for c in C:
        c=frozenset(c)
        if any((x,1-b) in c for x,b in c):continue
        if any(x in pins and pins[x]==b for x,b in c):continue
        out.append(frozenset((x,b) for x,b in c if x not in pins))
    return out

def components(C):
    ids={x for c in C for x,b in c};groups=[]
    while ids:
        H={min(ids)}
        while True:
            nxt=H|{x for c in C if any(y in H for y,b in c) for x,b in c}
            if nxt==H:break
            H=nxt
        ids-=H;groups.append((H,[c for c in C if any(x in H for x,b in c)]))
    return groups

def brute_component(C,vars,pins):
    rest=sorted(vars-set(pins))
    for a in product((0,1),repeat=len(rest)):
        w=dict(pins);w.update(zip(rest,a))
        if all(any(w[x]==b for x,b in c) for c in C):return w
    return None

def branch_component(C,V,k,H,B):
    if len(V)>B:return 'outside',None,0
    long=[sorted(c) for c in C if len(c)>k];num=math.prod(map(len,long))
    if num>2**H:return 'outside',None,0
    checked=0
    for choices in product(*long):
        pins={};ok=True
        for x,b in choices:
            if x in pins and pins[x]!=b:ok=False;break
            pins[x]=b
        if not ok:continue
        residual=simplify(C,pins);assert all(len(c)<=k for c in residual)
        checked+=1;w=brute_component(residual,V,pins)
        if w is not None:
            assert all(any(w[x]==b for x,b in c) for c in C)
            return 'yes',w,checked
    return 'no',None,checked

def run(F,k,H,B):
    C=P.parse(F);n=P.width(C);Cs=simplify(C,{})
    if any(not c for c in Cs):return 'no',None,0
    groups=components(Cs);w={};checked=0
    for V,G in groups:
        s,u,j=branch_component(G,V,k,H,B);checked+=j
        if s!='yes':return s,None,checked
        w.update(u)
    a=P.mark(tuple(w.get(i,0) for i in range(n)));assert P.verify(F,a)
    return 'yes',a,checked

rng=random.Random(1938);raw=branch=outside=components_count=0
for _ in range(500):
    n=rng.randrange(1,8);C=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,8))) for _ in range(rng.randrange(0,9))]
    F=P.encode(C);N=P.width(P.parse(F));truth=any(P.verify(F,P.mark(a)) for a in product((0,1),repeat=N))
    status,w,cost=run(F,2,100,100)
    assert (status=='yes')==truth
    raw+=1;branch+=cost;components_count+=len(components(simplify(P.parse(F),{})))
    s,_,_=run(F,2,0,2)
    if s=='outside':outside+=1
    elif s=='yes':assert truth
    else:assert not truth
# Exact arithmetic ratios at symbolic lambda=floor(log2 d); avoid allocating huge d.
last=0;scale=0
for j in range(20,121,5):
    lam=1<<j;rho=j;s=math.isqrt(lam)
    ratio=s//((rho+1)**2)
    assert ratio>last;last=ratio;scale+=1
print(f'actual raw formulas={raw}; residual component count={components_count}; finite k-oracle branch checks={branch}; small budget outside cases={outside}; symbolic eventual threshold growth checks={scale}')
