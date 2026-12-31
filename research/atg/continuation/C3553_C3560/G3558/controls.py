"""Differential controls for actual formed header, paid elapsed and rank predicate."""
from pathlib import Path
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

@lru_cache(None)
def native(q,yes):
    rows=[]
    for s in range(q):
        dest=s+1 if s+1<q else q+(not yes)
        rows.extend([N.Row(dest,(0,)*5+(1,)+(1,)*5)]*(4*3**5))
    E=N.serialize(rows,q,5)
    return E,N.parse(E,5)

def rank_emit(q,b):
    area=(q+2)*b
    return bytearray(int(k==area or ((k//b)>>(b-1-k%b))&1) for k in range(area+1))
def first_zero(E):
    return next(i for i,x in enumerate(E) if x==0)
def paid_time(q,n,L):
    return next((i for i in range(L+1) if Q.shape(q,n,i)==L),None)

cases=rankbits=tracebytes=0
for q in range(1,9):
    b=N.width(q)
    for yes in (False,True):
        E,parsed=native(q,yes)
        assert parsed[0]==q and first_zero(E)==q
        expected=bytearray()
        for i in range(q+2):expected.extend(N.bits(i,b))
        expected.append(1)
        assert rank_emit(q,b)==expected
        for F in (N.encode_formula([]),N.encode_formula([[(0,1)],[(0,0)]]),(1,0,1,0)):
            _,rows=parsed
            M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
            history=[Q.snap(M)]
            for _ in range(q):M.step();history.append(Q.snap(M))
            Z=Q.pack(E,F,history)
            assert paid_time(q,len(F),len(Z))==q
            assert paid_time(q,len(F),len(Z)+1) is None
            assert rank_emit(q,b)[:-1]==Z[:(q+2)*b]
            cases+=1;rankbits+=(q+2)*b+1;tracebytes+=len(Z)
print('actual header/time/rank controls',cases,'rank bit comparisons',rankbits,'physical trace bits',tracebytes)
