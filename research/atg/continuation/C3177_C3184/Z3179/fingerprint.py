"""Exact sufficiently-large extension rank fingerprints. Computes the
proved integer gcd formula, not huge field CP enumeration."""
from math import gcd,isqrt
from itertools import combinations
from functools import lru_cache

def isprime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def prime_above(n):return next(p for p in range(n+1,2*(n+1))if isprime(p))
def phi(n):return sum(gcd(n,i)==1 for i in range(1,n+1))
def ds(n):return [i for i in range(1,n+1)if n%i==0]
def G(profile,e):return sum(gcd(d,e)for d in profile)
def rank(profile,e):
    assert (1<<e)>=2*max(d//gcd(d,e)for d in profile)-2
    return 2*sum(profile)-G(profile,e)
def recover(n,vals):
    # n-1 independent samples suffice: d_i≤n; missing M(n)
    # recovered from identity n=∑ phi(i) M(i).
    M={}
    for j in range(1,n):
        v=2*n-vals[j-1]-sum(phi(d)*M[d]for d in ds(j)if d<j)
        assert v>=0 and v%phi(j)==0;M[j]=v//phi(j)
    v=n-sum(phi(j)*M[j]for j in range(1,n));assert v>=0 and v%phi(n)==0;M[n]=v//phi(n)
    c={}
    for j in range(n,0,-1):
        c[j]=M[j]-sum(c[d]for d in range(2*j,n+1,j));assert c[j]>=0
    out=tuple(d for d in range(1,n+1)for _ in range(c[d]));assert sum(out)==n
    return out
@lru_cache(None)
def parts(n,m):
    if not n:return [()]
    return [(d,)+p for d in range(min(n,m),0,-1)for p in parts(n-d,d)]
def pp(k):
    if k==1:return True
    p=next(d for d in range(2,k+1)if k%d==0)
    while k%p==0:k//=p
    return k==1

def paired_collision(n,E):
    P=[p for p in range(n//4+1,n//2+1)if isprime(p)and all(e%p for e in E)];D={}
    for p,q in combinations(P,2):
        S=p+q
        if S in D:
            r,s=D[S];a=(p,q)+(1,)*(n-S);b=(r,s)+(1,)*(n-S)
            assert sorted(a)!=sorted(b)
            assert all(rank(a,e)==rank(b,e)for e in E)
            return a,b,len(P)
        D[S]=(p,q)
    return None

def main():
    count=0;mincut=[]
    for n in range(1,31):
        p=prime_above(n);P=parts(n,n);d={}
        for x in P:
            vals=tuple(rank(x,p*j)for j in range(1,n));assert recover(n,vals)==tuple(sorted(x));count+=1
            assert vals not in d;d[vals]=x
        for j in range(n):
            if len({tuple(rank(x,p*k)for k in range(1,j+1))for x in P})==len(P):mincut.append(j);break
    print('exact profile inversion partitions',count,'n=1..30 minimal prefix sample counts',mincut)
    a=(10,3,3,2);b=(6,6,5,1);n=sum(a);assert n==sum(b)
    p=prime_above(n);E=[p*j for j in range(1,200)if pp(j)]
    assert all(rank(a,e)==rank(b,e)for e in E)
    # Infinite prime-power collision follows from equal per-prime
    # valuation counts, despite distinct composite support.
    def val(d,p):
        r=0
        while d%p==0:r+=1;d//=p
        return r
    for j in (2,3,5):assert sorted(val(d,j)for d in a)==sorted(val(d,j)for d in b)
    print('prime-power sample collision',a,b,'tested',len(E),'exponents; e=p*6 distinguishes',rank(a,p*6),rank(b,p*6))
    n=1000;P=[x for x in range(n//4+1,n//2+1)if isprime(x)]
    # Every chosen query meets large-field regime; e=n² plus one large
    # prime factor for the ten explicit hit primes.
    e0=prime_above(n);E=[e0*p for p in P[:10]]
    a,b,u=paired_collision(n,E);print('polynomial-degree collision n',n,'samples',len(E),'unhit primes',u,'pair A',a[:2],'pair B',b[:2],'ones',len(a)-2,'rank',rank(a,E[0]))
    n=2000;P=[x for x in range(n//4+1,n//2+1)if isprime(x)];D={}
    for p,q in combinations(P,2):D.setdefault(p+q,[]).append((p,q))
    S,pairs=max(D.items(),key=lambda kv:len(kv[1]));assert len({x for p in pairs for x in p})==2*len(pairs)
    e0=prime_above(n);C=2
    # Adaptive adversary: each e0*p removes at most one pair (actual
    # response on all unhit pairs equal). Preserve at least two.
    E=[];pool=pairs[:]
    for _ in range(len(pool)-2):
        e=e0*pool[0][0];E.append(e);pool=[(p,q)for p,q in pool if e%p and e%q]
    a=pool[0]+(1,)*(n-S);b=pool[1]+(1,)*(n-S);assert all(rank(a,e)==rank(b,e)for e in E)
    print('adaptive common-sum bank n',n,'pair count',len(pairs),'sum',S,'queries survived',len(E),'two survivors',pool)
if __name__=='__main__':main()
