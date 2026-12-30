"""Exact historical local Frege projection schema and generic coefficient bounds.
Not a full proof-numbering transport to original Oliveira EF."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
A=EF.Aren()
p=A.var(1);q=A.var(2);a=A.imp(p,q)
count=0;checks=0
def ev(i,w):
    op,*args=A.nodes[i]
    if op==0:return False
    if op==1:return True
    if op==2:return w[args[0]-1]
    if op==3:return not ev(args[0],w)
    x,y=map(lambda j:ev(j,w),args)
    if op==4:return x or y
    if op==5:return x and y
    if op==6:return (not x) or y
    if op==7:return x==y
    raise AssertionError(op)
def size(i):
    op,*args=A.nodes[i]
    return 1+(args[0].bit_length() if op==2 else sum(size(j) for j in args))
for F in [p,q,A.or_(p,q),a,A.iff(p,q),A.and_(p,q)]:
    for L in range(1,22):
        T=A.true
        for j in range(L): T=A.and_(A.or_(p,A.not_(p)),T)
        Pad=A.and_(F,T)
        assert size(Pad)>L
        # Actual fixed EFNative Frege projection rule 1 and MP rule 8.
        prem,con=EF.RULES[1];assert prem==[]
        line=A.inst(con,{'X':F,'Y':T});assert line==A.imp(Pad,F)
        pre,con=EF.RULES[8];env={'X':Pad,'Y':F}
        assert [A.inst(t,env) for t in pre]==[Pad,line]
        assert A.inst(con,env)==F
        for w in product([False,True],repeat=2):
            assert ev(Pad,w)==ev(F,w) and ev(line,w);checks+=1
        count+=1
print('actual historical local projection/MP schema instances',count,'literal finite semantics',checks)
k=0
for a,n,r,c in product([0,1,3,31,2**100],[0,1,5,100],[0,1,2,7],[0,1,5]):
    assert c*(a+n+2)**r <= (c*(a+1)**r)*(n+2)**r
    k+=1
print('exact arbitrary-size coefficient factor checks',k)
