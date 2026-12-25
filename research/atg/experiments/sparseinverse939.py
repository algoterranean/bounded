"""Finite controls only for Z939 sparse inverse and contraction reversals."""
import random
from itertools import product
rng=random.Random(939)
def mm(a,b,l):
    return [[sum(x*y for x,y in zip(row,col))%l for col in zip(*b)] for row in a]
def ident(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def inverse(pred,coeff,l):
    n=len(pred)
    B=[[0]*n for _ in range(n)]
    for i in range(n):
        r,w=i,1
        while r is not None:
            B[i][r]=w
            w=w*coeff[r]%l
            r=pred[r]
    return B
def mat(pred,coeff,l):
    A=ident(len(pred))
    for i,r in enumerate(pred):
        if r is not None:A[i][r]=(-coeff[i])%l
    return A
weighted=0; sols=0; graph=0; tt=0
for l in [2,3,5]:
    for _ in range(30):
        n=rng.randrange(1,20)
        pr=[rng.randrange(i) if i and rng.randrange(3) else None for i in range(n)]
        cf=[rng.randrange(1,l) for i in range(n)]
        A=mat(pr,cf,l);B=inverse(pr,cf,l)
        assert mm(A,B,l)==mm(B,A,l)==ident(n)
        weighted+=1
        for _ in range(3):
            b=[rng.randrange(l) for i in range(n)]
            x=[r[0] for r in mm(B,[[v] for v in b],l)]
            assert mm(A,[[v] for v in x],l)==[[v] for v in b]
            sols+=1
    for m in range(1,7):
        for _ in range(10):
            f=[rng.randrange(m) for i in range(m)]
            h=4;s=rng.randrange(m)
            pr=[(t-1)*m+f[r] if t else None for t in range(h+1) for r in range(m)]
            B=inverse(pr,[1]*len(pr),l)
            path=[s]
            for _ in range(h):path.append(f[path[-1]])
            for t,r in enumerate(path):
                assert B[t*m+s][:m]==[int(j==r) for j in range(m)]
            graph+=1
    for q in [2,3]:
        for n in range(6):
            for X in product([0,1],repeat=n):
                # Column permutation translation: row r in layer t has predecessor r-X[t-1].
                pr=[(t-1)*q+(r-X[t-1])%q if t else None for t in range(n+1) for r in range(q)]
                B=inverse(pr,[1]*len(pr),l)
                r=0
                for t in range(n+1):
                    assert [B[t*q+s][0] for s in range(q)]==[int(s==r) for s in range(q)]
                    for u in range(t+1):
                        d=sum(X[u:t])%q
                        for a,b in product(range(q),repeat=2):
                            assert B[t*q+a][u*q+b]==int(a==(b+d)%q)
                    if t<n:r=(r+X[t])%q
                tt+=1
print(f"PASS weighted actual two-sided inverses={weighted}; arbitrary RHS solves={sols}; graph path projections={graph}; fixed-bond permutation inverse/contraction profiles={tt}")
