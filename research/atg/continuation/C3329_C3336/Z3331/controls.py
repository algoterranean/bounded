"""Actual native raw clause owners and signed-unit append validation."""
from pathlib import Path
import sys
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3321_C3328/Z3323'))
from controls import N,parse,width
forms=[[],[[]],[[(0,0)]],[[(1,1)]],[[(2,0),(0,1)],[(1,1)]],
       [[(1,0)],[(1,1)]], [[(3,1),(3,0)]]]
queries=owners=matches=0
for C in forms:
    F=N.encode_formula(C)
    for n in range(width(C)):
        for p in (0,1):
            U=N.encode_formula([[(n,p)]])
            W=F+U; K=len(F)//3; T=len(W)//3
            candidates=[]
            for i in range(T):
                for j in range(i+1,T+1):
                    parsed=parse(W[3*i:3*j])
                    if parsed is not None and len(parsed)==1:
                        candidates.append((i,j))
            for q in range(T):
                owner=[(i,j) for i,j in candidates if i<=q<j]
                assert len(owner)==1
                i,j=owner[0]
                assert (j<=K) if q<K else (i==K and j==T)
                owners+=1
            assert parse(W)==C+[[(n,p)]] and width(parse(W))==width(C)
            assert len(U)==3*(n+5)
            for a in product((0,1),repeat=width(C)):
                assert N.raw_verify(W,a)==(N.raw_verify(F,a) and a[n]==p)
                matches+=1
            queries+=1
print("signed physical unit appends",queries,"unique clause owners",owners,"exact actual Val comparisons",matches)
