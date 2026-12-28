"""Finite controls for the explicit short-tag raw layout and counting scale."""
from itertools import product
from math import isqrt
from random import Random
r=Random(1355)
P=((0,True),(0,False)); Q=tuple(reversed(P))
def tag(m,t,f):return [P]*m+[Q]+[P]*len(t)+[Q]+[P if x==0 else Q for x in t]+f
def take_run(f,i):
    j=i
    while j<len(f) and f[j]==P:j+=1
    assert j<len(f) and f[j]==Q
    return j-i,j+1
def decode(f):
    m,j=take_run(f,0);L,k=take_run(f,j)
    assert all(x in (P,Q) for x in f[k:k+L])
    return m,tuple(0 if x==P else 1 for x in f[k:k+L]),f[k+L:]
def raw(f):
    out=[]
    for clause in f:
        out.extend((0,0,0))
        for j,s in clause:
            out.extend((0,1,0) if s else (0,1,1));out.extend((1,0,0)*(j+1));out.extend((1,0,1))
        out.extend((0,0,1))
    return tuple(out+[1])
def val(f,a):return all(any(a[j]==s for j,s in c) for c in f)
checks=0;tag_checks=0;seen=set()
for m in range(1,41):
    v=r.randrange(0,5)
    f=[tuple((r.randrange(v),bool(r.randrange(2))) for _ in range(r.randrange(5))) if v else () for j in range(r.randrange(6))]
    # width from actual occurrence, including free lower slots if there are gaps
    width=max((j+1 for c in f for j,_ in c),default=0)
    for t in product((0,1),repeat=r.randrange(1,6)):
        g=tag(m,t,f);assert decode(g)==(m,t,f);w=raw(g);assert w not in seen
        seen.add(w);tag_checks+=1
        for x in product((False,True),repeat=width):
            assert val(f,x)==val(g,x if width else (False,));checks+=1
count_checks=0
# Verify finite illustrative cardinal gap using integer exponent comparison, not huge words.
for lam in range(1000,20000,17):
    L=isqrt(lam);z=0
    while (z+1)**3<=lam:z+=1
    assert L>z
    assert 2*2**z<2**L
    count_checks+=1
print(f'unique exact marked tag/parse controls={tag_checks}; witness lift/projection checks={checks}; finite counting-gap controls={count_checks}')
