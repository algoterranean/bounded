"""Actual binary multiplication tensor recognition given invertible slice
and cyclic vector; original local algebra collision and filtration."""
from itertools import product
from functools import reduce
from random import Random
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C3193_C3200/Z3195'))
from truncated import localtensor,detpoly,short,check
sys.path.insert(0,str(R/'C3169_C3176/Z3171'))
from interp import Field
K=Field(1)
def xor(xs):return reduce(int.__xor__,xs,0)
def e(n,i):return tuple(int(i==j)for j in range(n))
def trans(A):return tuple(zip(*A))
def add(A,B):return tuple(tuple(x^y for x,y in zip(a,b))for a,b in zip(A,B))
def mm(A,B):return tuple(tuple(K.dot(a,b)for b in zip(*B))for a in A)
def mv(A,v):return K.mv(A,v)
def inv(A):return K.invmat(A)
def mat(n,v):return tuple(v[i*n:(i+1)*n]for i in range(n))
def flat(A):return sum(A,())
def lincomb(v,B):return tuple(xor(a&b[j]for a,b in zip(v,B))for j in range(len(B[0])))
def slices(T,n):return tuple(tuple(tuple(T[(i*n+j)*n+h]for j in range(n))for h in range(n))for i in range(n))
def to_tensor(S,n):return tuple(S[i][h][j]for i,j,h in product(range(n),repeat=3))
def randinv(n,rng):
    A=[list(e(n,i))for i in range(n)]
    for _ in range(6*n):
        if n<2:break
        i,j=rng.sample(range(n),2);A[i]=[a^b for a,b in zip(A[i],A[j])]
    return tuple(map(tuple,A))
def basis(vectors):
    piv={};out=[]
    for v in vectors:
        w=list(v)
        for j,b in sorted(piv.items()):
            if w[j]:w=[a^x for a,x in zip(w,b)]
        p=next((j for j,x in enumerate(w)if x),None)
        if p is not None:piv[p]=tuple(w);out.append(tuple(v))
    return out

def recognize(T,n,mask,v):
    S0=slices(T,n)
    A=mat(n,lincomb(mask,[flat(z)for z in S0]));Ai=inv(A)
    S=tuple(mm(Ai,z)for z in S0)
    # Cyclic vector certifies independence and actual eval inversion.
    C=trans([mv(z,v)for z in S]);Ci=inv(C)
    def coord(z):return mv(Ci,mv(z,v))
    def from_coord(a):return mat(n,lincomb(a,[flat(z)for z in S]))
    for X,Y in product(S,repeat=2):
        z=mm(X,Y)
        if z!=mm(Y,X)or from_coord(coord(z))!=z:raise ValueError('not commutative composition algebra')
    I=tuple(e(n,i)for i in range(n));assert from_coord(coord(I))==I
    # Actual algebra coordinates from product of normalized slices.
    table=sum((coord(mm(X,Y))for X,Y in product(S,repeat=2)),())
    # Tensor equivalence: original second input transformation C maps
    # algebra coordinate y to S_y v; output transformation C^-1 A^-1.
    L=mm(Ci,Ai)
    assert to_tensor(tuple(mm(mm(L,z),C)for z in S0),n)==table
    # Frob^r on basis S_i, with 2^r >= n. Kernel basis via elimination.
    r=(n-1).bit_length();P=[]
    for z in S:
        w=z
        for _ in range(r):w=mm(w,w)
        P.append(coord(w))
    # Nullspace of Frobenius matrix over F2, exact elimination.
    F=[list(row)for row in trans(P)];piv=[];rr=0
    for j in range(n):
        k=next((k for k in range(rr,n)if F[k][j]),None)
        if k is None:continue
        F[k],F[rr]=F[rr],F[k]
        for i in range(n):
            if i!=rr and F[i][j]:F[i]=[a^b for a,b in zip(F[i],F[rr])]
        piv.append(j);rr+=1
    J=[]
    for j in range(n):
        if j not in piv:
            w=[0]*n;w[j]=1
            for i,p in enumerate(piv):w[p]=F[i][j]
            assert not any(mv(trans(P),w));J.append(tuple(w))
    filtration=[n,len(J)];old=J
    while old:
        new=basis(coord(mm(from_coord(x),from_coord(y)))for x,y in product(old,J))
        assert len(new)<len(old);filtration.append(len(new));old=new
    return table,tuple(filtration),coord(I)

def transformed(T,n,unit,rng):
    P,Q,R=(randinv(n,rng)for _ in range(3));S=slices(T,n)
    U=tuple(mm(mm(R,mat(n,lincomb(a,[flat(z)for z in S]))),trans(Q))for a in P)
    mask=mv(inv(trans(P)),unit);v=mv(inv(trans(Q)),unit)
    return to_tensor(U,n),mask,v

def squarezero(n):
    return tuple(int((i==0 and h==j)or(j==0 and h==i))for i,j,h in product(range(n),repeat=3))
def squarezero5():
    # m0,m1,m2,m01,m02; exact linear outputs for square-zero radical.
    return [((1,0,0),(1,0,0),(1,1,1)),((0,1,0),(0,1,0),(0,1,0)),((0,0,1),(0,0,1),(0,0,1)),((1,1,0),(1,1,0),(0,1,0)),((1,0,1),(1,0,1),(0,0,1))]

def main():
    A=localtensor(1,3);B=squarezero(3);assert detpoly(A,3)==detpoly(B,3)=={(0,0,0)}
    for e0 in (1,2,3,4,5):
        check(Field(e0),A,short(3),3);check(Field(e0),B,squarezero5(),3)
    print('literal all-field rank5 collision T_A',''.join(map(str,A)),'T_B',''.join(map(str,B)),'same symbolic determinant',detpoly(A,3),'ten exact CP checks')
    rng=Random(3203);cnt=coords=0
    fixtures=[(A,3,(3,2,1,0)),(B,3,(3,2,0)),(localtensor(2,2),4,(4,2,0)),(localtensor(1,5),5,(5,4,3,2,1,0)),(squarezero(6),6,(6,5,0)),(localtensor(3,1),3,(3,0)),(localtensor(3,2),6,(6,3,0))]
    for T,n,expected in fixtures:
        for _ in range(6):
            U,a,v=transformed(T,n,e(n,0),rng);V,J,unit=recognize(U,n,a,v);assert J==expected
            # Recovered table unit is actual two-sided identity.
            for x in range(n):
                X=e(n,x)
                assert all(xor(unit[i]&V[(i*n+x)*n+h]for i in range(n))==X[h]for h in range(n))
                assert all(xor(unit[i]&V[(x*n+i)*n+h]for i in range(n))==X[h]for h in range(n))
            cnt+=1;coords+=n**3
        print('n',n,'radical filtration',expected,'six transformed original tensors')
    # Fully concise S=span(I,E12,E23) and supplied cyclic vector;
    # noncommuting pair => exact guard rejects, not a malformed witness.
    n=3;I=tuple(e(n,i)for i in range(n));X=((0,1,0),(0,0,0),(0,0,0));Y=((0,0,0),(0,0,1),(0,0,0));S=(I,X,Y)
    v=(0,1,1);assert len(basis([mv(z,v)for z in S]))==3
    assert mm(X,Y)!=mm(Y,X)
    U=to_tensor(S,n)
    assert len(basis([flat(z)for z in S]))==3
    try:recognize(U,n,(1,0,0),v)
    except ValueError:pass
    else:raise AssertionError('noncommuting slice space accepted')
    # A zero cyclic vector cannot pass the exact evaluation basis guard.
    try:recognize(A,3,(1,0,0),(0,0,0))
    except StopIteration:pass
    else:raise AssertionError('bad cyclic vector accepted')
    print('actual recognition cases',cnt,'original coordinate transport checks',coords,'noncommuting and noncyclic guards rejected')
if __name__=='__main__':main()
