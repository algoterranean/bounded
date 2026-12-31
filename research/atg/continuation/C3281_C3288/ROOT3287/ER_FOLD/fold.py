"""Actual native ER equivalence for disjoint literal copies of same rank CNF."""
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(B/'C3273_C3280/A3278'))
from seed import raw, State, Reduction, target_refutation, pullback,parse_raw,encode_proof,check_er_native

def copies(F,j):
    P=State(F);n=P.n;db=P.db
    def shift(l,i):return (abs(l)+i*n)*(1 if l>0 else -1)
    return raw([[shift(l,i)for l in C]for i in range(j)for C in db])

def lift(F,p,j):
    P=State(F);N=copies(F,j)
    return pullback(N,encode_proof([],0),F,p,range(1,P.n+1),range(len(P.db)))

def fold(F,p,j):
    P=State(F);N=copies(F,j)
    return pullback(F,encode_proof([],0),N,p,list(range(1,P.n+1))*j,list(range(len(P.db)))*j)

for k,T,d in [(0,(1,),(1,1,1)),(1,(1,0,0,1),(2,2,1))]:
    R=Reduction(T,d,k,0b11);F=tuple(R.raw)+(1,)
    if k==0:
        P=State(F);i=P.emit(('s',2,0,1,frozenset()));p=encode_proof(P.records,i)
    else:p=target_refutation(F,R)
    assert check_er_native(F,p)
    for j in (2,3):
        C=copies(F,j);q=lift(F,p,j);assert q and check_er_native(C,q[0])
        r=fold(F,q[0],j);assert r and check_er_native(F,r[0])
        print('rank',k,'copies',j,'base/conjoined raw bits',len(F),len(C),'proof/lift/fold bits',len(p),len(q[0]),len(r[0]),'new records',q[2],r[2])
