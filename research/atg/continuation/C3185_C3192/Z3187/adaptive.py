"""Adaptive positive-divisor fingerprint via prime-power marginals then
positive composite support expansion. Uses exact proven gcd rank formula."""
from pathlib import Path
import sys,heapq
from math import gcd
from functools import lru_cache
from random import Random
B=Path(__file__).resolve().parents[2];sys.path.insert(0,str(B/'C3177_C3184/Z3179'))
from fingerprint import isprime,prime_above,parts,G
@lru_cache(None)
def divs(j):return tuple(x for x in range(1,j+1)if j%x==0)
@lru_cache(None)
def phi(j):return sum(gcd(j,x)==1 for x in range(1,j+1))
@lru_cache(None)
def primepowers(n):
    P=[x for x in range(2,n+1)if isprime(x)];v=[]
    for p in P:
        t=p
        while t<=n:v.append(t);t*=p
    return tuple(P),tuple(sorted(v))

def recover(n,query):
    P,PP=primepowers(n);p=prime_above(n);M={};Q=[]
    def sample(j):
        v=2*n-query(p*j)-sum(phi(d)*M.get(d,0)for d in divs(j)if d<j)
        assert v>=0 and v%phi(j)==0;M[j]=v//phi(j);Q.append(j)
    sample(1)
    for d in PP:sample(d)
    primes=[a for a in P if M[a]>0]
    seen=set(M);queue=[]
    def extend(d):
        for a in primes:
            z=d*a
            if z<=n and z not in seen:heapq.heappush(queue,z);seen.add(z)
    for d in tuple(M):
        if M[d]>0:extend(d)
    while queue:
        d=heapq.heappop(queue);sample(d)
        if M[d]>0:extend(d)
    c={}
    for j in sorted(M,reverse=True):
        if not M[j]:continue
        c[j]=M[j]-sum(v for d,v in c.items()if d%j==0);assert c[j]>=0
    result=tuple(j for j in sorted(c)for _ in range(c[j]));assert sum(result)==n
    return result,Q,primes,tuple(d for d in M if M[d]>0)

def main():
    checks=0
    for n in range(1,27):
        for x in parts(n,n):
            out,Q,P,D=recover(n,lambda e:2*n-G(x,e));assert out==tuple(sorted(x))
            assert set(D)=={d for a in x for d in divs(a)}
            checks+=1
    print('adaptive inverse exact partitions',checks,'n=1..26')
    rng=Random(3187)
    for n in [100,1000,10000]:
        samples=[]
        # Distinct prime components maximize marginal support; random
        # mixed profiles probe candidate expansion instead of only primes.
        for _ in range(6):
            x=[];rem=n
            while rem:
                d=rng.randint(1,min(rem,100));x.append(d);rem-=d
            out,Q,P,D=recover(n,lambda e:2*n-G(x,e));assert out==tuple(sorted(x))
            samples.append(len(Q))
        pows=len(primepowers(n)[1]);print('n',n,'prime-power marginals',pows,'min/max adaptive samples',min(samples),max(samples),'full prefix baseline',n-1)
if __name__=='__main__':main()
