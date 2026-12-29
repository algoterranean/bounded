"""Actual historical Val for the at-least-k pack query on small fixed rosters."""
from pathlib import Path
from itertools import product,combinations
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
def enc(C):return Q.mark(N.encode_formula(C))
def width(C):return max((i+1 for c in C for i,b in c),default=0)
def K(R,k):
    m=len(R);base=m;offs=[];CNF=[]
    for i,C in enumerate(R):
        d=width(C);offs.append((base,d))
        for c in C:CNF.append([(i,0)]+[(base+j,b) for j,b in c])
        base+=d
    if k>m:CNF.append([])
    elif k:
        # Finite small-fixture expansion. General construction uses a
        # polynomial-size counting/verifier Cook circuit.
        for I in combinations(range(m),m-k+1):CNF.append([(i,1) for i in I])
    if base:CNF.append([(base-1,0),(base-1,1)])
    return enc(CNF),offs,base
Rlist=[
    [[],[[]],[[(0,1)]],[[(0,0)],[(0,1)]]],
    [[[(1,1),(0,0)]], [[(0,1)]], [[]]],
    [[],[]], [[[]]], []
]
cases=vals=packtests=0
for R in Rlist:
    raws=list(map(enc,R));m=len(R)
    ideal=[any(Q.val(F,Q.mark(a)) for a in product((0,1),repeat=width(C))) for F,C in zip(raws,R)]
    statuses=[];maxpack=None
    for k in range(m+2):
        F,offs,b=K(R,k);anytrue=False
        for a in product((0,1),repeat=b):
            w=Q.mark(a);got=bool(Q.val(F,w));vals+=1
            mask=a[:m]
            expected=sum(mask)>=k and all(not bit or Q.val(raws[i],Q.mark(a[o:o+d]))
                for i,(bit,(o,d)) in enumerate(zip(mask,offs)))
            assert got==expected
            if got:
                anytrue=True;packtests+=1
                if k==sum(ideal):maxpack=mask
        statuses.append(anytrue);cases+=1
    assert statuses==[k<=sum(ideal) for k in range(m+2)]
    assert list(map(bool,maxpack))==ideal
print('actual roster threshold CNFs',cases,'Val assignments',vals,'valid packs',packtests,
      'exact maximal positive masks',len(Rlist))
