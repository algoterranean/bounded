from itertools import product
from random import Random
r=Random(1191)
checks=0

def parity(x): return x.bit_count()&1
def chi(a,t): return -1 if parity(a&t) else 1

def fwht(v):
    v=list(v);h=1
    while h<len(v):
        for i in range(0,len(v),2*h):
            for j in range(i,i+h):
                a,b=v[j],v[j+h];v[j]=a+b;v[j+h]=a-b
        h*=2
    return v

def matmul(H,u):
    return sum(parity(row&u)<<i for i,row in enumerate(H))

def support(a,q,R):
    return sum(bool((a>>(i*q))&((1<<q)-1))<<i for i in range(R))

# Test the full Fourier support identity and parity-predictor correlation
# for correlated and unrelated fixed hidden blocks.
for R,q,n,tests in [(2,1,2,40),(3,1,2,30),(2,2,2,12),(3,2,1,10)]:
    Q=q*R;den=16;Hcount=1<<(n*Q);T=1<<Q
    for trial in range(tests):
        u=[r.randrange(1<<n) for _ in range(R)]
        if trial%3==0:u=[u[0]]*R # maximally correlated invariants
        dtotal=0;coeffs={s:0 for s in range(1,1<<R)}
        corr={s:0 for s in coeffs}
        # enumerate all matrices, use a synthetic discriminator that can
        # be arbitrary; entries are exact rational acceptance counts / den.
        for flat in product(range(1<<n),repeat=Q):
            ht=sum(matmul(flat[i*q:(i+1)*q],u[i])<<(i*q) for i in range(R))
            h=[r.randrange(den+1) for t in range(T)]
            # Add a high-support signal to force positive gaps in some tests.
            if trial%2==0:h[ht]=den
            coeff=fwht(h)
            dtotal+=T*h[ht]-sum(h)
            assert T*h[ht]-sum(h)==sum(coeff[a]*chi(a,ht) for a in range(1,T));checks+=1
            for a in range(1,T):
                s=support(a,q,R);coeffs[s]+=coeff[a]*chi(a,ht)
                # Predictor outputs a·t if discriminator accepts, its
                # complement otherwise. Correlation numerator after
                # conditioning r_i = a_i^T H_i.
                if n*Q<=6:
                    cc=sum((2*h[t]-den)*chi(a,t)*chi(a,ht) for t in range(T))
                    corr[s]+=cc
                    checks+=1
        assert dtotal==sum(coeffs.values());checks+=1
        if dtotal>0:
            S=max(coeffs,key=coeffs.get)
            assert coeffs[S]*((1<<R)-1)>=dtotal;checks+=1
        if n*Q<=6:
            assert all(corr[s]==2*coeffs[s] for s in coeffs);checks+=len(coeffs)

# Uniform conditioning of rows on one chosen random parity-vector r.
for _ in range(20000):
    n=r.randrange(1,25);q=r.randrange(1,10)
    a=r.randrange(1,1<<q);target=r.randrange(1<<n)
    pivot=(a&-a).bit_length()-1
    H=[r.randrange(1<<n) for i in range(q)]
    x=target
    for i in range(q):
        if i!=pivot and (a>>i)&1:x^=H[i]
    H[pivot]=x
    agg=0
    for i in range(q):
        if (a>>i)&1:agg^=H[i]
    assert agg==target
    u=r.randrange(1<<n)
    assert parity(a&matmul(H,u))==parity(target&u)
    checks+=2

# Candidate-list mask transforms: any of bounded many invariants recovers
# common z with its corresponding public block. No actual security test.
for _ in range(12000):
    n=r.randrange(1,24);q=r.randrange(1,18);R=r.randrange(1,7)
    U=[r.randrange(1<<n) for i in range(R)];z=r.randrange(1<<q)
    H=[[r.randrange(1<<n) for j in range(q)] for i in range(R)]
    c=[z^matmul(H[i],u) for i,u in enumerate(U)]
    for u in U:
        candidates=[c[i]^matmul(H[i],u) for i in range(R)]
        assert z in candidates
        checks+=1
print(f"{checks:,} finite Fourier-support, conditioning and mask controls passed")
