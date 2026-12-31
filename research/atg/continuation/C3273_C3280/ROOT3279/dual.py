"""Actual GF2 paired-factor duals and coordinate-local discrepancy certificates."""
from pathlib import Path
import sys
from random import Random
RDIR=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(RDIR/'C3265_C3272/D3266'))
from canon import Plan,reference_base,A,P,N

def pair(b,c):
    z=sum(v<<j for j,v in enumerate(c))
    return sum(z<<(i*len(c)) for i,v in enumerate(b) if v)

def dot(x,y):return (x&y).bit_count()&1

def duals(cols):
    """Choose actual independent pivot rows then invert the literal submatrix."""
    k=len(cols);piv={}
    for a in cols:
        while a:
            p=a.bit_length()-1
            if p in piv:a^=piv[p]
            else:piv[p]=a;break
        else:raise ValueError('dependent paired factors')
    rows=list(piv)
    assert len(rows)==k
    mat=[sum(((a>>p)&1)<<i for i,a in enumerate(cols)) | (1<<(k+r))
         for r,p in enumerate(rows)]
    for i in range(k):
        j=next(j for j in range(i,k) if (mat[j]>>i)&1)
        mat[i],mat[j]=mat[j],mat[i]
        for j in range(k):
            if j!=i and (mat[j]>>i)&1:mat[j]^=mat[i]
    assert all((z&((1<<k)-1))==1<<i for i,z in enumerate(mat))
    return [sum(1<<p for j,p in enumerate(rows) if (z>>(k+j))&1)for z in mat]

def product_dot(ds,bs,ii,jj):
    """Kronecker dual contraction without allocating enormous paired matrix."""
    assert len(ii)==len(jj)
    return int(all(dot(ds[i],bs[j]) for i,j in zip(ii,jj)))

def discrepancy(plan,sigma,first,t,x):
    """The checked local invalidity certificate only needs one address."""
    if not(0<=t<plan.K and 0<=x<plan.N):return False
    return first(t,x)!=plan.bit(t*3*plan.N+x,sigma)
