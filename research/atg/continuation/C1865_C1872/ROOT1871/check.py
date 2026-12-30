from pathlib import Path
import importlib.util,sys
from itertools import product
from random import Random
rng=Random(1871)
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('z1871raw',p);P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)

# Finite truth table compiler: genuine raw marked witness x for accepted table rows.
# Used to validate logical signed reductions; this is not the production succinct Cook compiler.
rawchecks=certchecks=bits_total=0

def raw(bits, allowed):
    X=list(product((0,1),repeat=bits));s=set(allowed)
    # Include tautological width markers so empty/complete truth tables retain actual width.
    C=[((i,0),(i,1)) for i in range(bits)]
    C.extend(tuple((i,1-v) for i,v in enumerate(x)) for x in X if x not in s)
    return P.encode(tuple(C))

def sign_query(allowed,b):
    global rawchecks,certchecks,bits_total
    allowed=set(allowed);F=raw(b,allowed);bits_total+=len(F);clauses=P.parse(F)
    allx=list(product((0,1),repeat=b));actual=[];neg=[]
    for x in allx:
        istrue=P.verify(F,P.mark(x));assert istrue==(x in allowed);rawchecks+=1
        if istrue:actual.append(x)
        else:
            ix=next(i for i,cl in enumerate(clauses) if all(x[j]!=bit for j,bit in cl));neg.append((x,ix))
    if actual:
        w=P.mark(actual[0]);assert P.verify(F,w);certchecks+=1
        return True,actual[0]
    assert len(neg)==len(allx)
    for x,ix in neg:assert all(x[j]!=bit for j,bit in clauses[ix]);certchecks+=1
    return False,None

def bits(x,b):return tuple((x>>i)&1 for i in range(b))
def unbits(x):return sum(v<<i for i,v in enumerate(x))
# Nested bounded quantifiers, each rail is computed by a raw existential query or
# its signed complement. Compare to independent semantic evaluation.
nodecount=0
for trial in range(120):
    n=4;a=[rng.randrange(2) for _ in range(n*n*n)]
    leaf=lambda x,y,z:bool(a[x*n*n+y*n+z])
    quants=[rng.randrange(2) for _ in range(3)] # 1=exists,0=forall
    def evaluate(depth,prefix):
        if depth==3:return leaf(*prefix)
        K=[evaluate(depth+1,prefix+[v]) for v in range(n)]
        return any(K) if quants[depth] else all(K)
    def signed(depth,prefix):
        global nodecount
        if depth==3:return leaf(*prefix)
        children=[signed(depth+1,prefix+[v]) for v in range(n)]
        target=[bits(v,2) for v,val in enumerate(children) if val==bool(quants[depth])]
        got,w=sign_query(target,2);nodecount+=1
        if got:assert children[unbits(w)]==bool(quants[depth])
        return got if quants[depth] else not got
    assert evaluate(0,[])==signed(0,[])
print('nested bounded-quantifier rail fixtures:',120,'signed query nodes:',nodecount)
# Actual signed query for interval subsets; independently verify binary search/minimum.
# Recheck prefix absence and current positive invariant with explicit signed queries.
mincases=steps=0
for t in range(250):
    b=rng.randint(1,5);n=1<<b;Pset={x for x in range(n) if rng.randrange(4)==0}
    if not Pset:Pset={rng.randrange(n)}
    l,r=0,n-1
    while l<r:
        m=(l+r)//2
        got,w=sign_query([bits(v,b) for v in range(l,m+1) if v in Pset],b)
        if got:r=m
        else:l=m+1
        ip,_=sign_query([bits(v,b) for v in range(l,r+1) if v in Pset],b)
        neg,_=sign_query([bits(v,b) for v in range(l) if v in Pset],b)
        assert ip and not neg;steps+=1
    assert l==min(Pset);mincases+=1
print('certificate-backed binary minima:',mincases,'signed interval steps:',steps)
print('actual marked raw checks:',rawchecks,'certificate checks:',certchecks,'raw bits:',bits_total)
