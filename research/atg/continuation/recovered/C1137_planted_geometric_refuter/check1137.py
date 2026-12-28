from itertools import product,permutations
from fractions import Fraction
from random import Random
from plant_geo1137 import *
from native_wrapper1130 import encode_formula,raw_verify
r=Random(1137);counts={}
def add(key,n=1):counts[key]=counts.get(key,0)+n
# Exact moments and distribution on every matrix in small finite spaces.
for q,n,m in [(3,1,3),(3,2,3),(5,1,3),(5,2,2),(3,1,5)]:
    Z=[z for z in product((0,1),repeat=m) if any(z)]
    N=len(Z);R=q**n;T=q**(n*m)
    hits=[0]*N;pair_hits=[[0]*N for _ in Z];kernel=[]
    for flat in product(range(q),repeat=n*m):
        A=[flat[i*m:(i+1)*m] for i in range(n)]
        ids=[j for j,z in enumerate(Z) if all(sum(a*b for a,b in zip(row,z))%q==0 for row in A)]
        kernel.append(len(ids))
        for i in ids:
            hits[i]+=1
            for j in ids:pair_hits[i][j]+=1
    assert all(h==T//R for h in hits)
    assert all(pair_hits[i][j]==(T//R if i==j else T//R**2) for i in range(N) for j in range(N))
    mean=Fraction(sum(kernel),T);var=Fraction(sum(c*c for c in kernel),T)-mean**2
    assert mean==Fraction(N,R) and var==mean*(1-Fraction(1,R))
    TV=sum(abs(Fraction(c,T*mean)-Fraction(1,T)) for c in kernel)/2
    assert 4*TV**2*mean<=1-Fraction(1,R)
    add('exact planted count and TV',T+N*N)
# Direct geometric compiler and witness projection.
for _ in range(80):
    q=r.choice([3,5,7]);n=r.randrange(1,4);m=r.randrange(1,5)
    A,z=plant(q,n,m,r);W=lift(q,z)
    assert geo_verify(q,A,W) and signed_project(q,A,W)==z
    cnf,a,cells=compile_geo(q,A,W)
    assert sat(cnf,a)
    assert extract(q,cells,a)==W
    W_bad=[row[:] for row in W];W_bad[0][0]=0
    c2,a2,_=compile_geo(q,A,W_bad)
    assert not sat(c2,a2)
    add('planted rank/explicit checked SAT clauses',len(cnf)+len(c2))
# Confirm literal native encoding once on a small positive instance.
A=[[0]];W=lift(3,[1]);cnf,a,cells=compile_geo(3,A,W)
raw=encode_formula(cnf)
assert raw_verify(raw,tuple(a))
add('literal raw CNF verifier',1)
# Adaptive exposure experiment, exhaustive over 8! permutations.
# Fixed solver checks y then guesses y+1. Observer reveals actual guess.
K=8;q=1;runs=K//(2*(q+1));survive=[0]*(runs+1)
for P in permutations(range(K)):
    seen={}
    survive[0]+=1
    for j in range(runs):
        y=next(v for v in range(K) if v not in seen.values())
        x=y; seen[x]=P[x]
        if P[x]!=y:x=(y+1)%K
        seen[x]=P[x]
        if P[x]!=y:break
        survive[j+1]+=1
assert all(2*survive[j+1]<=survive[j] for j in range(runs))
add('exhaustive permutation branch controls',survive[0])
for _ in range(20000):
    m=r.randrange(1,2000);q=r.randrange(1,150)
    K=1<<r.randrange(1,24);rr=K//(2*(q+1))
    i=r.randrange(0,rr+1)
    a=r.randrange(0,i*(q+1)+1)
    assert 2*a<=K
    if K>=4*(q+1): assert 2*(q+1)<=K-a
    if K>=(3*m+2)*2*(q+1):assert rr>=3*m+2
    b=(m+2).bit_length();C=r.randrange(1,6)
    assert 2**(b*C)<=(2*(m+2))**C
    add('probability and scale inequalities')
for k,v in counts.items():print(k,v)
print('permutation survival:',survive)
print('TOTAL',sum(counts.values()))
