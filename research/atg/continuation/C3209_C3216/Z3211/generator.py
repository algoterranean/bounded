"""Factoring-free cyclic generator for actual commutative slice algebra.
Given invertible slice A, no supplied cyclic vector or field factorization."""
from pathlib import Path
from itertools import product
from random import Random
import sys
B=Path(__file__).resolve().parents[2];sys.path.insert(0,str(B/'C3201_C3208/Z3203'))
from algebra import *

def solve(rows,rhs,m):
    A=[list(r)+[z]for r,z in zip(rows,rhs)];r=0;piv=[]
    for j in range(m):
        k=next((i for i in range(r,len(A))if A[i][j]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r]
        for i in range(len(A)):
            if i!=r and A[i][j]:A[i]=[x^y for x,y in zip(A[i],A[r])]
        piv.append(j);r+=1
    if any(row[-1]and not any(row[:-1])for row in A):raise ValueError('inconsistent linear system')
    x=[0]*m
    for i,j in enumerate(piv):x[j]=A[i][-1]
    K=[]
    for j in range(m):
        if j not in piv:
            y=list(e(m,j))
            for i,k in enumerate(piv):y[k]=A[i][j]
            K.append(tuple(y))
    assert all(xor(a*b for a,b in zip(row,x))==b for row,b in zip(rows,rhs))
    return tuple(x),K

def coords(B,v):return solve(trans(B),v,len(B))[0]
def spanmat(B,n):return [flat(X)for X in B]

def commuting_projection(L,W,t):
    # Wcolumns t×r, P=Wcolumns Y. Enforce YW=I and LS commute.
    r=len(W)
    if r==0:return tuple((0,)*t for _ in range(t))
    C=trans(W);coeff=[]
    for i,j in product(range(r),range(t)):
        Y=tuple(tuple(int(a==i and b==j)for b in range(t))for a in range(r))
        P=mm(C,Y)
        eq=flat(mm(Y,C))+sum((flat(add(mm(P,S),mm(S,P)))for S in L),())
        coeff.append(eq)
    rhs=flat(tuple(e(r,i)for i in range(r)))+(0,)*(len(L)*t*t)
    y,_=solve(trans(coeff),rhs,r*t)
    Y=tuple(y[i*t:(i+1)*t]for i in range(r));P=mm(C,Y)
    assert mm(P,P)==P and all(mm(P,S)==mm(S,P)for S in L)
    assert all(mv(P,w)==w for w in W)
    assert len(basis(trans(P)))==r
    return P

def generator(T,n,mask):
    S0=slices(T,n);A=mat(n,lincomb(mask,[flat(z)for z in S0]));Ai=inv(A)
    S=tuple(mm(Ai,z)for z in S0);SB=[flat(z)for z in S]
    if len(basis(SB))!=n:raise ValueError('not concise')
    # Actual commutativity and closure, no cyclic vector yet.
    for X,Y in product(S,repeat=2):
        Z=mm(X,Y)
        if Z!=mm(Y,X):raise ValueError('not commutative')
        coords(SB,flat(Z)) # inconsistent => not closed
    # Frobenius kernel in the actual matrix algebra.
    F=[];r=(n-1).bit_length()
    for X in S:
        Y=X
        for _ in range(r):Y=mm(Y,Y)
        F.append(coords(SB,flat(Y)))
    _,J=solve(trans(F),(0,)*n,n)
    Jmat=[mat(n,lincomb(j,SB))for j in J]
    JV=basis([mv(X,e(n,i))for X in Jmat for i in range(n)])
    r=len(JV);t=n-r
    if t!=n-len(J):return None,(t,n-len(J)),0
    # Q basis contains JV first, quotient complement second. Matrices
    # preserving JV descend to bottom-right t×t action.
    Q=trans(basis(JV+[e(n,i)for i in range(n)]));Qi=inv(Q)
    L=[]
    for X in S:
        X2=mm(mm(Qi,X),Q)
        assert all(X2[i][j]==0 for i in range(r,n)for j in range(r))
        L.append(tuple(row[r:]for row in X2[r:]))
    v=(0,)*t;W=[];steps=0
    while len(W)<t:
        P=commuting_projection(L,W,t)
        # Choose any nonzero vector in kernel: column of I-P.
        w=next(u for i in range(t)if any(u:=tuple(a^b for a,b in zip(e(t,i),mv(P,e(t,i))))))
        assert not any(mv(P,w))
        v=tuple(a^b for a,b in zip(v,w));new=basis([mv(X,v)for X in L]);assert len(new)>len(W)
        # Verify exact direct support preservation in finite fixture.
        assert len(basis(new+W))==len(new)
        W=new;steps+=1
    lift=mv(Q,(0,)*r+v)
    assert len(basis([mv(X,lift)for X in S]))==n
    return lift,(t,n-len(J)),steps

def fixture_product(n):
    return tuple(int(i==j==h)for i,j,h in product(range(n),repeat=3))
def mixed():
    # squarezero3 × F2^2 regular.
    a=squarezero(3);b=fixture_product(2);n=5;T=[0]*(n**3)
    for o,s,X in ((0,3,a),(3,2,b)):
        for i,j,k in product(range(s),repeat=3):T[((o+i)*n+j+o)*n+k+o]=X[(i*s+j)*s+k]
    return tuple(T)

def main():
    rng=Random(3211);cases=total=mx=0
    fixtures=[(localtensor(1,3),3,e(3,0)),(squarezero(3),3,e(3,0)),(localtensor(2,3),6,e(6,0)),(localtensor(3,1),3,e(3,0)),(localtensor(1,5),5,e(5,0)),(squarezero(6),6,e(6,0)),(fixture_product(8),8,(1,)*8),(mixed(),5,(1,0,0,1,1))]
    for T,n,unit in fixtures:
        top=None;steps=[]
        for _ in range(5):
            U,mask,_=transformed(T,n,unit,rng) # cyclic vector deliberately ignored
            v,top,k=generator(U,n,mask);assert v is not None
            table,J,one=recognize(U,n,mask,v);steps.append(k);cases+=1;total+=n**3;mx=max(mx,k)
        print('regular dimension',n,'top dimensions',top,'generator steps',steps,'radical filtration',J)
    # Transpose regular squarezero3 is faithful noncyclic: dim S=dim V,
    # top2, semisimple quotient1. Check after arbitrary mode changes.
    T=to_tensor(tuple(trans(X)for X in slices(squarezero(3),3)),3)
    for _ in range(5):
        U,mask,_=transformed(T,3,e(3,0),rng);v,top,k=generator(U,3,mask);assert v is None and top==(2,1)
        # Complete finite check all 8 candidate vectors noncyclic.
        S0=slices(U,3);A=mat(3,lincomb(mask,[flat(z)for z in S0]));S=[mm(inv(A),X)for X in S0]
        assert all(len(basis([mv(X,w)for X in S]))<3 for w in product((0,1),repeat=3))
    print('exact regular recognition',cases,'coordinate transports',total,'max complement iterations',mx,'nonregular faithful rejects',5,'exhaustive cyclic rejects',40)
if __name__=='__main__':main()
