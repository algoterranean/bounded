"""Finite exact modular/Bezout controls for Z984 (prime bases)."""
from math import gcd
from itertools import product

def mul(a,b,q,D,A):
    r=[0]*(2*D-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%q
    for k in range(2*D-2,D-1,-1):
        r[k-D]=(r[k-D]+A*r[k])%q
    return tuple(r[:D])
def add(a,b,q):return tuple((x+y)%q for x,y in zip(a,b))
def sub(a,b,q):return tuple((x-y)%q for x,y in zip(a,b))
def scale(a,s,q):return tuple(x*s%q for x in a)
def powr(a,n,q,D,A):
    r=(1,)+(0,)*(D-1)
    while n:
        if n&1:r=mul(r,a,q,D,A)
        a=mul(a,a,q,D,A);n//=2
    return r
def vp(n,l):
    k=0
    while n%l==0:n//=l;k+=1
    return k
def primes(d):return [l for l in range(2,d+1) if d%l==0 and all(l%k for k in range(2,int(l**.5)+1))]
def generator(q):return next(a for a in range(2,q) if len({pow(a,i,q) for i in range(q-1)})==q-1)
cnt=0;bez=0;lte=0;chart=0
for d,q,N in [(2,5,1),(2,5,2),(2,5,3),(3,7,1),(3,7,2),(4,17,2),(6,13,1),(6,13,2)]:
    D=d**N;A=generator(q); one=(1,)+(0,)*(D-1);z=(0,1)+(0,)*(D-2); zero=(0,)*D
    assert powr(z,D,q,D,A)==scale(one,A,q)
    Q=q**D-1;assert Q%((q-1)*D)==0
    U=powr(z,q**D,q,D,A);assert U==z;cnt+=1
    x=[powr(z,d**i,q,D,A) for i in range(N)]
    assert all(powr(x[i],d,q,D,A)==x[i+1] for i in range(N-1))
    assert powr(x[-1],d,q,D,A)==scale(one,A,q)
    # normalize alternate chart x_j=1, then recover t-inverse from one unit-coordinate relation
    for i in range(N):
        inv=powr(x[i],Q-1,q,D,A)
        t=inv; xx=[mul(u,inv,q,D,A) for u in x]
        assert xx[i]==one
        ti=mul(xx[i+1],powr(t,d-2,q,D,A),q,D,A) if i<N-1 else scale(powr(t,d-1,q,D,A),A,q)
        assert mul(t,ti,q,D,A)==one
        chart+=1
    for j in range(1,D//2+1):
        Qp=q**j-1;g=gcd(D,Qp)
        for l in primes(d):
            assert vp(Qp,l)==vp(q-1,l)+vp(j,l);lte+=1
        c=(pow(A,Qp//g,q)-1)%q;assert c
        r=powr(z,Qp,q,D,A);h=sub(powr(z,q**j,q,D,A),z,q)
        v=zero;prod=one
        for _ in range(D//g):
            v=add(v,prod,q);prod=mul(prod,r,q,D,A)
        zi=scale(powr(z,D-1,q,D,A),pow(A,-1,q),q)
        v=scale(mul(v,zi,q,D,A),pow(c,-1,q),q)
        assert mul(v,h,q,D,A)==one
        # full polynomial coefficient quotient verifying v*h ≡1 mod f
        pol=[0]*(2*D-1)
        for i,u in enumerate(v):
            for k,w in enumerate(h):pol[i+k]=(pol[i+k]+u*w)%q
        pol[0]=(pol[0]-1)%q
        quot=[0]*(D-1)
        for k in range(2*D-2,D-1,-1):
            quot[k-D]=pol[k];pol[k-D]=(pol[k-D]+A*pol[k])%q;pol[k]=0
        assert not any(pol)
        # (negative quotient) f + v h = 1
        bez+=1
print(f"PASS Frobenius identities={cnt}; explicit Bezout identities={bez}; LTE valuation checks={lte}; alternate chart unit normalizations={chart}")
