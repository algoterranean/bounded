"""Exact finite-field spectral-period controls; no native history factorization."""
from itertools import product
from random import Random

def mm(a,b,p):
    return [[sum(v*w for v,w in zip(row,col))%p for col in zip(*b)] for row in a]
def pw(a,n,p):
    r=[[int(i==j) for j in range(len(a))]for i in range(len(a))]
    while n:
        if n&1:r=mm(r,a,p)
        n//=2
        if n:a=mm(a,a,p)
    return r
def jordan(n,lam):
    return [[lam if i==j else (1 if j==i+1 else 0) for j in range(n)] for i in range(n)]
def kron(a,b,p):
    return [[x*b[i][j]%p for x in row for j in range(len(b))] for row in a for i in range(len(b))]
def accum(a):
    n=len(a)
    return [row+[0]*n for row in a]+[[int(i==j) for j in range(n)]*2 for i in range(n)]
def bound(p,d,b):
    v=1
    for j in range(1,b+1):v*=p**j-1
    a=1
    while a<d:a*=p
    return a*v
def check(M,p,b,rng):
    d=len(M);P=bound(p,d,b)
    assert pw(M,d+P,p)==pw(M,d,p)
    for T in [0,d-1,d,d+P,10**12+rng.randrange(1000)]:
        t=T if T<d else d+(T-d)%P
        assert pw(M,T,p)==pw(M,t,p)
def main():
    rng=Random(878);cases=0
    for p in (2,3,5):
        for n in (1,2,3,7,16):
            for lam in range(p):
                A=jordan(n,lam)
                check(A,p,1,rng);cases+=1
                if n<=3:
                    M=accum(kron(A,A,p));check(M,p,1,rng);cases+=1
    # x²+x+1 irreducible over F2; x²+1 over F3.
    for p,A in [(2,[[0,1],[1,1]]),(3,[[0,2],[1,0]])]:
        for M in [A,accum(A),kron(A,A,p),accum(kron(A,A,p))]:
            check(M,p,2,rng);cases+=1
    print(f'G878 {cases} exact period cases, {5*cases} exact reduced-index powers including large T PASS')
if __name__=='__main__':main()
