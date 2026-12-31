"""Actual native adaptive SAT reply transcripts and threshold boundary controls."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
from outer import N,mark,unmark,val
sys.path.insert(0,str(R/'C3137_C3144/Z3139'))
from st_tensor import parse_raw

def raw(C):return mark(N.encode_formula(C))
def query(seed,pre,i):
    b=(seed >> i%3)&1
    b^=sum(pre[j]*(1+(j%2)) for j in range(len(pre)))%2
    k=1+(seed+i+sum(pre))%3
    C=[[(0,True)],[(0,bool(b))]]+[[(j,True),(j,False)] for j in range(1,k)]
    return raw(C)
def sat(F):
    n,_=parse_raw(unmark(F))
    return next((mark(x) for x in product((0,1),repeat=n) if val(F,mark(x))),None)
def legitimate(seed,a):
    return all(not b or sat(query(seed,a[:i],i)) is not None for i,b in enumerate(a))
def honest(seed,r):
    a=[]
    for i in range(r):a.append(int(sat(query(seed,a,i)) is not None))
    return tuple(a)
def enc(a):
    z=0
    for b in a:z=2*z+b
    return z
checked=feas=boundary=0
for seed,r in product(range(8),range(1,6)):
    A=list(product((0,1),repeat=r))
    good=[enc(a) for a in A if legitimate(seed,a)]
    T=enc(honest(seed,r))
    assert max(good)==T
    for z in range(2**r):
        assert ((any(v>=z for v in good) and not any(v>=z+1 for v in good))==(z==T))
        boundary+=1
    checked+=len(A);feas+=len(good)
# Nonmonotone truth masks: actual adaptive midpoint yields adjacent edge.
searches=iterations=0
for d in range(1,9):
    for middle in product((0,1),repeat=d-1):
        mask=(1,)+middle+(0,);lo,hi=0,d
        while lo+1<hi:
            mid=(lo+hi)//2
            if mask[mid]:lo=mid
            else:hi=mid
            iterations+=1
        assert hi==lo+1 and mask[lo] and not mask[hi]
        searches+=1
print("actual adaptive oracle transcript candidates",checked,"feasible",feas,"threshold boundaries checked",boundary)
print("nonmonotone adjacent searches",searches,"midpoint decisions",iterations)
