"""Finite actual raw tag and safe-library controls; trivial fixtures, no hardness tested."""
from pathlib import Path
import itertools,sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw
def enc(C):return bytes(raw.encode(tuple(tuple(c) for c in C)))
def mark(w):return bytes(raw.mark(tuple(w)))
def tag(C,t,k):
    v=raw.width(C)
    return C+tuple(((v,1),(v,0)) if t>>j&1 else ((v,0),(v,1)) for j in range(k))
rng=random.Random(2396)
nVal=0;avoids=0
for m in range(1,26):
    C=tuple(((i,(m>>i)&1),) for i in range(4))
    F=enc(C);v=raw.width(C);k=(m+1).bit_length()
    candidates=[enc(tag(C,t,k)) for t in range(m+2)]
    assert len(set(candidates))==m+2
    library=rng.sample(candidates,m+1)
    chosen=next(K for K in candidates if K not in library);assert chosen not in library
    avoids+=m+1
    for K in candidates:
        for w in itertools.product((0,1),repeat=v):
            for bit in (0,1):
                assert Q.val(F,mark(w))==Q.val(K,mark(w+(bit,)));nVal+=1
# Finite control: actual contradictory units when no hit; finite sparse positive slots
# for each fixed pair, verified using actual raw Val.
nConf=0;accepts=0
for j in range(8):
    hits=[]
    for m in range(1,60):
        for r in range(10):
            T=m%3!=0
            positive=(m in {r+3,2*r+9})
            C=(((0,1),),) if positive else (((0,0),),((0,1),))
            F=enc(C)
            h=lambda idx:mark((1,)) if idx>=r+1 else mark((0,))
            verdict= T and all(not Q.val(F,h(l)) for l in range(r+1))
            if verdict:accepts+=1
            if verdict and Q.val(F,h(j)):
                assert r<j and m in {r+3,2*r+9}
                hits.append(m);nConf+=1
    assert all(m<=2*max(0,j-1)+9 for m in hits)
# Finite stream waiting adversary against illustrative learner that permits again after every finite conflict.
def permit_at(t,seen): return t>=max(seen,default=0)+2
seen=[];t=1
for _ in range(16):
    while not permit_at(t,seen): t+=1
    seen.append(t);t+=1
assert len(seen)==16
print('raw distinct-tag witness identities',nVal,'finite blocked-library comparisons',avoids,
      'first-r guard accepted controls',accepts,'actual conflicting accepted checks',nConf,
      'finite observation-only adversarial permits',len(seen))
