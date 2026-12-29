"""Independent adaptive path/collision/potential controls with actual raw Val."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from collections import Counter
from random import Random
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
rng=Random(12340)
def key(i,b):
    return Q.mark(N.encode_formula((((i,b),),((2,0),(2,1)))))
raws=[key(i,b) for i in range(3) for b in (0,1)]
words=list(product((0,1),repeat=3))
def val(raw,w):return bool(Q.val(raw,Q.mark(w)))
# Cache exact native Val, then all abstract branch checks consume literal relation.
truth=[[val(raw,w) for w in words] for raw in raws]
r=4;Npath=64;Omega=list(range(Npath));tau=F(1,8)
controls=gains=branchchecks=stops=cauchy=0
for trial in range(24):
    # arbitrary deterministic path depending on common labels and prior sign/earliest witness.
    # Random table keyed by whole earlier semantic prefix; generated once, shared across A.
    plan={}
    def query(sig,history,k):
        key=(sig,history,k)
        if key not in plan:plan[key]=(rng.randrange(len(raws)),rng.randrange(len(words)))
        return plan[key]
    def branch(A,sig):
        hist=();first=None;v=0
        for k in range(r):
            i,w=query(sig,hist,k)
            hit=next((x for x in A if truth[i][x]),None)
            sign=int(hit is not None);v=2*v+sign
            if first is None and not sign and truth[i][w]:first=w
            hist+=(i,w,sign,hit),
        return first,v
    A=[]
    for step in range(18):
        data=[branch(A,sig) for sig in Omega]
        c=Counter(y for y,v in data if y is not None)
        prob={w:F(x,Npath) for w,x in c.items()}
        kappa=sum((x*x for x in prob.values()),F(0))
        delta=sum(prob.values(),F(0))
        if prob:assert kappa>=delta*delta/len(prob);cauchy+=1
        # Adaptive valid empirical distributions: replace up to 2 paths in 64
        # by another existing path (atom error <=2/64=tau/4).
        sample=Omega[:]
        for _ in range(2):sample[rng.randrange(Npath)]=rng.randrange(Npath)
        est=Counter(branch(A,sig)[0] for sig in sample)
        estimates={w:F(est[w],Npath) for w in range(len(words))}
        assert all(abs(estimates[w]-prob.get(w,F(0)))<=tau/4 for w in estimates)
        w=max(estimates,key=estimates.get)
        if estimates[w]<tau/2:
            assert kappa<tau;stops+=1;break
        assert prob.get(w,F(0))>=tau/4 and w not in A
        nextA=A+[w];new=[branch(nextA,sig) for sig in Omega]
        assert all(v<=u and (u>v if y==w else True) for (y,v),(z,u) in zip(data,new))
        gain=F(sum(v for _,v in new)-sum(v for _,v in data),Npath)
        assert gain>=tau/4;gains+=1;branchchecks+=Npath
        A=nextA
    else:raise AssertionError('finite catalogue not exhausted')
    controls+=1
print('independent literal branch/changed-history families',controls,'adaptive promotions',gains,'lex comparisons',branchchecks,
      'valid empirical stopping',stops,'global image collision bounds',cauchy,'raw Val cache',len(raws)*len(words))
