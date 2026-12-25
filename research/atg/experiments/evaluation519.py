"""G519 pure finite multiset/valuation/CRT/projection-rank controls."""
from itertools import product
from math import comb,prod,isqrt
from fractions import Fraction
import random
rng=random.Random(519)
def comps(n,k):
    if k==1:yield (n,);return
    for i in range(n+1):
        for t in comps(n-i,k-1):yield (i,)+t
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def integer_rank(M):
    rows=[list(map(Fraction,r)) for r in M];rank=0
    for j in range(len(rows[0])):
        pos=next((i for i in range(rank,len(rows)) if rows[i][j]),None)
        if pos is None:continue
        rows[rank],rows[pos]=rows[pos],rows[rank]
        q=rows[rank][j];rows[rank]=[x/q for x in rows[rank]]
        for i in range(rank+1,len(rows)):
            q=rows[i][j];rows[i]=[x-q*y for x,y in zip(rows[i],rows[rank])]
        rank+=1
    return rank
def rank(rows):
    basis={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j not in basis:basis[j]=x;break
            x^=basis[j]
    return len(basis)
def primefacts(n):
    out={};p=2
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p+=1
    if n>1:out[n]=out.get(n,0)+1
    return out
def valmatrix(xs,ts):
    A=[]
    for t in ts:
        f=[primefacts(t+x) for x in xs]
        for p in sorted({p for d in f for p in d}):
            A.append(tuple(d.get(p,0) for d in f))
    return A
def matvec(A,v):return tuple(sum(a*x for a,x in zip(row,v)) for row in A)
def evalprod(xs,t,v):return prod((t+x)**n for x,n in zip(xs,v))
# One offset collisions at size 2, another full augmented rank for this alphabet.
xs=[0,1,2,3];A=valmatrix(xs,[1]);B=valmatrix(xs,[2])
d=(1,-2,0,1);assert sum(d)==0 and not any(matvec(A,d))
assert integer_rank([(1,)*4]+B)==4
assert len({evalprod(xs,1,v) for v in comps(2,4)})==9
assert len({evalprod(xs,2,v) for v in comps(2,4)})==10
checks=0;cutchecks=0
for _ in range(100):
    K=rng.randrange(2,6);xs=sorted(rng.sample(range(16),K));ts=rng.sample(range(1,12),rng.randrange(1,4))
    A=valmatrix(xs,ts);m=rng.randrange(1,5)
    verts=list(comps(m,K));keys=[tuple(evalprod(xs,t,v) for t in ts) for v in verts]
    for i,v in enumerate(verts):
        for j,w in enumerate(verts):
            assert (keys[i]==keys[j])==(matvec(A,sub(v,w))==(0,)*len(A));checks+=1
    p=rng.randrange(m+1);q=rng.randrange(m+1)
    L=[(a,b,matvec(A,sub(a,b))) for a,b in product(comps(p,K),comps(q,K))]
    R=[(a,b,matvec(A,sub(a,b))) for a,b in product(comps(m-p,K),comps(m-q,K))]
    sig={d for a,b,d in L}&{neg(d) for a,b,d in R}
    sigmasks={d:sum(1<<j for j,(a,b,e) in enumerate(R) if d==neg(e)) for d in {d for a,b,d in L}}
    assert rank(sigmasks[d] for a,b,d in L)==len(sig)
    # Product ratios give the same test relation, checked per local signature.
    vals={}
    for a,b,d in L+R:
        ratio=tuple(Fraction(evalprod(xs,t,a),evalprod(xs,t,b)) for t in ts)
        if d in vals:assert vals[d]==ratio
        else:vals[d]=ratio
    assert len(set(vals.values()))==len(vals);cutchecks+=1
print(f"passed {checks} exact valuation/product equivalences, {cutchecks} partial evaluation matrix-rank cuts; size2 collision 9 vs10 and full augmented rank example")
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def primes_after(d,g):
    arr=[];p=max(2,d+1)
    while len(arr)<g:
        if prime(p):arr.append(p)
        p+=1
    return arr
def crt_group(xs,inds):
    primes=primes_after(max(xs)-min(xs),len(inds));P=prod(primes);t=0
    for j,p in zip(inds,primes):
        z=P//p;t+=(-xs[j])*z*pow(z,-1,p)
    t=t%P or P
    beta=[]
    for j,p in zip(inds,primes):
        beta.append(primefacts(t+xs[j])[p])
        assert all((t+x)%p!=0 for k,x in enumerate(xs) if k!=j)
    return t,P,primes,beta
crt_checks=0;prod_checks=0
for K in range(2,8):
    xs=sorted(rng.sample(range(1,60),K));U=max(xs)
    for g in range(1,K+1):
        groups=[list(range(i,min(K,i+g))) for i in range(0,K,g)]
        enc=[crt_group(xs,I) for I in groups]
        for m in range(1,5):
            observed=set()
            for v in comps(m,K):
                key=[]
                for I,(t,P,prs,betas) in zip(groups,enc):
                    val=evalprod(xs,t,v);key.append(val);B=(P+U).bit_length()
                    assert val<1<<(m*B)
                    # known prime valuation directly, no general large factoring.
                    for j,p,beta in zip(I,prs,betas):
                        tmp=val;e=0
                        while tmp%p==0:e+=1;tmp//=p
                        assert e==beta*v[j];crt_checks+=1
                assert tuple(key) not in observed;observed.add(tuple(key));prod_checks+=1
print(f"passed CRT group isolation {crt_checks} known valuation checks and {prod_checks} injective multiset/evaluation-budget controls")
def cplus(s,k):
    if s==k==0:return 1
    return comb(s-1,k-1) if s>=k>=1 else 0
def formula(K,g,m,p,q):
    A=min(p,m-q);B=min(q,m-p)
    total=0
    for a in range(A+1):
        for b in range(B+1):
            h=p-q-(a-b)
            if g==K:
                if h:continue
            elif a+max(h,0)>A or b+max(-h,0)>B:continue
            for u in range(g+1):
                for v in range(g-u+1):
                    total+=comb(g,u)*comb(g-u,v)*cplus(a,u)*cplus(b,v)
    return total
proj=0
for K in range(1,5):
    for m in range(0,5):
        for p in range(m+1):
            for q in range(m+1):
                L=[sub(a,b) for a,b in product(comps(p,K),comps(q,K))]
                R=[sub(a,b) for a,b in product(comps(m-p,K),comps(m-q,K))]
                for g in range(K+1):
                    U={d[:g] for d in L};V={neg(d[:g]) for d in R}
                    expected=formula(K,g,m,p,q)
                    assert len(U&V)==expected
                    masks={d:sum(1<<j for j,e in enumerate(R) if d==neg(e[:g])) for d in U}
                    assert rank(masks[d[:g]] for d in L)==expected
                    if p==m and q==0:
                        assert expected==(comb(m+g,g) if g<K else comb(m+K-1,K-1))
                    proj+=1
print(f"passed {proj} exact coordinate-projected signed compatibility matrix/rank checks")
