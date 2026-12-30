"""Deterministic binary witness or original full IPS compiler at concise
square rank n with explicitly supplied GF4 rank-n factor word."""
from pathlib import Path
import sys
from itertools import product
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3153_C3160/G3156'))
import sliceips3156 as S
R,P=S.R,S.P

def mul4(a,b):
    o=0
    while b:
        if b&1:o^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return o

def inv4(a):return mul4(a,a) if a else None
def sx(L):
    o=0
    for a in L:o^=a
    return o

def matrix_mul(A,B,mul=mul4):
    return [[sx(mul(a,b) for a,b in zip(row,col)) for col in zip(*B)]for row in A]
def identity(n):return [[int(i==j) for j in range(n)]for i in range(n)]
def binary_inv(A):
    n=len(A);B=[list(row)+identity(n)[i]for i,row in enumerate(A)]
    for i in range(n):
        j=next((j for j in range(i,n)if B[j][i]),None)
        if j is None:return None
        B[i],B[j]=B[j],B[i]
        for j in range(n):
            if j!=i and B[j][i]:B[j]=[a^b for a,b in zip(B[j],B[i])]
    return [row[n:]for row in B]

def bits(v):return sum(int(a)<<i for i,a in enumerate(v))
def basis(vs):
    # Binary Gaussian elimination storing coordinates in original columns.
    piv={}
    for i,v in enumerate(vs):
        a=bits(v);c=1<<i
        while a:
            j=a.bit_length()-1
            if j in piv:
                b,d=piv[j];a^=b;c^=d
            else:piv[j]=(a,c);break
    return piv
def solve(piv,v):
    a=bits(v);c=0
    while a:
        j=a.bit_length()-1
        if j not in piv:return None
        b,d=piv[j];a^=b;c^=d
    return c

def flat(T,n,axis):
    return [[T[(a*n+b)*n+c] for a,b,c in product(range(n),repeat=3) if (a,b,c)[axis]==i]for i in range(n)]
def decode_wire(w,n):
    if len(w)!=6*n*n+1 or any(b not in (0,1)for b in w)or w[-1]!=1:return None
    return [w[i]+2*w[i+1] for i in range(0,len(w)-1,2)]
def wire(w):return bytes([b for a in w for b in (a&1,(a>>1)&1)]+[1])
def cp(T,n,w,mul):
    if len(w)!=3*n*n:return False
    Z={}
    for l in range(n):
        a,b,c=(w[(3*l+j)*n:(3*l+j+1)*n]for j in range(3))
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:
                        v=mul(x,y)
                        for h,t in enumerate(c):
                            if t:
                                ix=(i*n+j)*n+h
                                Z[ix]=Z.get(ix,0)^mul(v,t)
    return all(T[i]==x for i,x in Z.items()) and sum(v!=0 for v in Z.values())==sum(T)

def prepare(T,n,w4):
    if type(n)is not int or n<1 or len(T)!=n**3 or any(v not in (0,1)for v in T):return None
    if any(len(basis(flat(T,n,a)))!=n for a in range(3)):return None
    w=decode_wire(w4,n)
    if w is None or not cp(T,n,w,mul4):return None
    N=[];C=[];pivots=[]
    for l in range(n):
        a,b,c=(w[(3*l+j)*n:(3*l+j+1)*n]for j in range(3))
        m=[mul4(x,y)for x in a for y in b]
        pivot=next((i for i,v in enumerate(m)if v),None)
        if pivot is None:return None
        s=m[pivot];q=inv4(s);N.append(tuple(mul4(v,q)for v in m))
        C.append(tuple(mul4(s,v)for v in c));pivots.append(pivot)
    # Exact Galois-normalized line closure, guaranteed on concise valid input.
    if len(set(N))!=n or any(tuple(mul4(v,v)for v in m)not in set(N)for m in N):return None
    A=[list(sx(col)for col in zip(*N))[i*n:(i+1)*n]for i in range(n)]
    if any(v not in (0,1)for row in A for v in row):return None
    Ai=binary_inv(A)
    if Ai is None:return None
    slices=[[T[(i*n+j)*n+h]for i,j in product(range(n),repeat=2)]for h in range(n)]
    # Binary coefficients of A in actual binary slice basis.
    asmask=solve(basis(slices),sum(A,[]))
    if asmask is None:return None
    aslices=[i for i in range(n)if asmask>>i&1]
    # Left mode normalization by actual A^{-1}.
    Tn=bytes(sx(Ai[i][l]*T[(l*n+j)*n+h]for l in range(n))for i,j,h in product(range(n),repeat=3))
    for i,j in product(range(n),repeat=2):
        assert sx(Tn[(i*n+j)*n+h]for h in aslices)==int(i==j)
    return w,N,C,pivots,A,Ai,aslices,Tn

def compile_with_w4(T,n,w4):
    pp=prepare(T,n,w4)
    if pp is None:return None
    w,N,C,pivots,A,Ai,aslices,Tn=pp
    for h in range(n):
        B=[[Tn[(i*n+j)*n+h]for j in range(n)]for i in range(n)]
        B2=matrix_mul(B,B,lambda a,b:a&b)
        bad=next(((i,j)for i,j in product(range(n),repeat=2)if B2[i][j]!=B[i][j]),None)
        if bad is not None:
            q=S.compile_ips(Tn,(n,n,n),n,aslices,h,*bad)
            assert q is not None
            # Pull back exact original X/Y/Z via rectangular/basis map.
            p=S.env['pullback']((n,n,n),n,(Ai,identity(n),identity(n)),q)
            assert p is not None and S.parse_packet(p,(n,n,n),n)
            return 'no',p
    # All normalized slices idempotent implies eigenvalues C_lh binary;
    # invertible binary C then makes every M_l normalized line binary.
    assert all(v in (0,1)for row in C+N for v in row)
    out=[]
    for l,m in enumerate(N):
        i,j=divmod(pivots[l],n)
        out.extend(m[a*n+j]for a in range(n))
        out.extend(m[i*n+b]for b in range(n))
        out.extend(C[l])
    assert cp(T,n,out,lambda a,b:a&b)
    return 'yes',bytes(out+[1])
