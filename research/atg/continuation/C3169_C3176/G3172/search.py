from itertools import product
import sys
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3161_C3168/G3164'))
from saturated3164 import *
def example(n):
    vs=[[1,2]+[0]*(n-2),[1,3]+[0]*(n-2)]+[list(int(i==j)for i in range(n))for j in range(2,n)]
    vs.append([sx(v[i]for v in vs)for i in range(n)])
    T=tuple(sx(mul4(mul4(v[i],v[j]),v[h])for v in vs)for i,j,h in product(range(n),repeat=3))
    assert all(a in (0,1)for a in T)
    return T,vs
def sl(T,n,m):
    return [[sx(T[(i*n+j)*n+h]for h in range(n)if m>>h&1)for j in range(n)]for i in range(n)]
for n in (4,5,6,7):
    T,vs=example(n);best=0;found=None
    for a in range(1,1<<n):
        A=sl(T,n,a);Ai=binary_inv(A)
        if Ai is None:continue
        for b in range(1,1<<n):
            B=matrix_mul(Ai,sl(T,n,b),lambda a,b:a&b);B2=matrix_mul(B,B,lambda a,b:a&b)
            r=len(basis([[x^y for x,y in zip(u,v)]for u,v in zip(B,B2)]))
            if r>best:best=r;found=(a,b)
    print(n,best,found)
