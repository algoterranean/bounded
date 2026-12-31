"""Decision on the genuinely paid structurally guarded ATA power subfamily.
No original SAT formula or witness is an input. Reject insufficient payment.
"""
from pathlib import Path
from itertools import product
import sys
RDIR=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(RDIR/'C3249_C3256/ROOT3255'))
import power3255 as P

def rank(rows):
    piv={}
    for a in rows:
        while a:
            p=a.bit_length()-1
            if p in piv:a^=piv[p]
            else:piv[p]=a;break
    return len(piv)

def slices(T,n,a,c):
    return [tuple(sum(int(T[(i*n+j)*n+h])<<j for j in range(a))
                  for i in range(a)) for h in range(c)]

def flatten(A,a):
    return sum(v<<(i*a) for i,v in enumerate(A))

def structural(T,n,m,c):
    """Common pivot, rank-one and independent derivative slices.
    Additional to prior literal guard; every exact ST image meets these."""
    a=3*m
    A=slices(T,n,a,c)
    piv=[i for i in range(a) if i%3!=2]
    if any(((B[i]>>j)&1)!=0 for B in A[:-1] for i in piv for j in piv):return None
    if any(((A[-1][i]>>j)&1)!=int(i==j) for i in piv for j in piv):return None
    if not all(rank(B)==1 for B in A[:-1]):return None
    if rank([flatten(B,a) for B in A[:-1]])!=c-1:return None
    return A

def affine_decide(A,m):
    """Exact binary affine slice rank minimization, after payment check."""
    for mask in range(1<<(len(A)-1)):
        b=list(A[-1])
        for k,B in enumerate(A[:-1]):
            if mask>>k&1:b=[x^y for x,y in zip(b,B)]
        if rank(b)==2*m:return True,mask
    return False,None

def decide(F,j,a=1):
    # Reject malformed huge exponent BEFORE materializing a power.
    L=len(F)
    if type(j) is not int or not 1<=j<=L.bit_length():return False
    z=P.decode(F,j,a)
    if z is None:return False
    data,X,n,k,m,c,s=z
    q=c-1
    # Require 2^q <= physical dense input, checked without huge power.
    if q>=len(X).bit_length():return False
    if not P.guard(F,j,a):return False
    T=P.B.decode(P.U.decode(data,a)[0],a)[4]
    A=structural(T,n,m,c)
    return A is not None and affine_decide(A,m)[0]

def amplified_gap(n,k,s,j):
    M,lo=P.bounds(n,k,s,j)
    assert 2*s**(j-1)>=n**(j-1)
    assert 4*(lo-k**j)>=j*n**(j-1)
    return lo-k**j
