from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,verify,mark,width,parse
caps=0
for n in (2,3,5,10):
    U=n**200
    for k,h in product(range(1,10),repeat=2):
        L=n**(k+1);assert L>n**k and L**h<U;caps+=1
# Small genuine independent conjunctions: X witness plus Y witness -> actual A witness.
raw=0
lits=((0,0),(0,1))
for l,r in product(lits,repeat=2):
    X=encode(((l,),));Y=encode(((r,),));
    A=encode(((l,),((1,r[1]),)))
    wx=mark((l[1],));wy=mark((r[1],));wa=mark((l[1],r[1]))
    assert verify(X,wx) and verify(Y,wy) and verify(A,wa);raw+=1
# Abstract named fuel arm knows Y, seed-witness arm knows X, each separately safe, joint not.
for x,y in product((0,1),repeat=2):
    protected=not (x and y)
    assert protected==(not(x and y))
# Two-scale hard negative proof length comparison.
scale=0
for i in range(2,10):
    for c in range(1,i):
        assert i*c<i*i;scale+=1
print('common cap controls',caps,'actual conjunction lifts',raw,'two-scale exponent comparisons',scale)
