"""Finite algebraic controls for C1108; no proof-complexity assertion is tested here."""
from itertools import product
from random import Random
from math import prod
rng=Random(1108)
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def mm(A,B,p):return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]
def sub(A,B,p):return [[(x-y)%p for x,y in zip(row,col)] for row,col in zip(A,B)]
def transpose(A):return [list(c) for c in zip(*A)]
def inverse(A,p):
    n=len(A); R=[row[:]+e for row,e in zip(A,eye(n))]
    for j in range(n):
        k=next((k for k in range(j,n) if R[k][j]),None)
        if k is None:return None
        R[j],R[k]=R[k],R[j]
        a=pow(R[j][j],-1,p);R[j]=[x*a%p for x in R[j]]
        for k in range(n):
            if k==j:continue
            a=R[k][j]; R[k]=[(x-a*y)%p for x,y in zip(R[k],R[j])]
    return [r[n:] for r in R]
def invmat(n,p):
    while True:
        U=[[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        V=inverse(U,p)
        if V is not None:return U,V
def rowcol(U,V,p):
    n=len(V);N=len(U);assert mm(V,U,p)==eye(n)
    E=sub(eye(N),mm(U,V,p),p)
    assert mm(E,E,p)==E
    assert not any(map(any,mm(V,E,p))) and not any(map(any,mm(E,U,p)))
    checked=0
    for i,j in product(range(N),repeat=2):
        if E[i][j]:
            a=[(x*pow(E[i][j],-1,p))%p for x in E[i]]
            b=[r[j] for r in E]
            A=V+[a];B=[r+[x] for r,x in zip(U,b)]
            assert mm(A,B,p)==eye(n+1);checked+=1
    return checked

def trace(A,p):return sum(A[i][i] for i in range(len(A)))%p
def traceprod(P,I,p):
    R=eye(len(P[0]))
    for i in I:R=mm(R,P[i],p)
    return trace(R,p)
def run():
    pivots=split=weyl=units=traces=tel=0
    for p,N,n in product((2,3,5),(3,4,5),(1,2)):
        for _ in range(10):
            U0,V0=invmat(N,p);U=[r[:n] for r in U0];V=V0[:n]
            pivots+=rowcol(U,V,p)
            S=[r[n:] for r in U0];T=V0[n:];E=sub(eye(N),mm(U,V,p),p)
            assert mm(E,S,p)==S and mm(T,E,p)==T and mm(T,S,p)==eye(N-n)
            assert mm(V+T,[u+s for u,s in zip(U,S)],p)==eye(N)
            split+=1
    # Weyl controls in prime fields for q | p-1; and matrix units for all q.
    for p,q in ((3,2),(5,4),(7,3),(7,6),(11,5),(13,4)):
        z=next(a for a in range(1,p) if pow(a,q,p)==1 and all(pow(a,k,p)!=1 for k in range(1,q)))
        for blocks in (1,2,3):
            N=q*blocks;perm=list(range(N));rng.shuffle(perm)
            groups=[sorted(perm[i*q:(i+1)*q]) for i in range(blocks)]
            U=[[0]*N for i in range(N)];V=[[0]*N for i in range(N)]
            for g in groups:
                for k,i in enumerate(g):U[i][i]=pow(z,k,p);V[g[(k+1)%q]][i]=1
            assert mm(U,V,p)==[[z*x%p for x in row] for row in mm(V,U,p)]
            Up=Vp=eye(N)
            for k in range(q):Up=mm(Up,U,p);Vp=mm(Vp,V,p)
            assert Up==Vp==eye(N);weyl+=1
            E={}
            for i,j in product(range(q),repeat=2):
                A=[[0]*N for _ in range(N)]
                for g in groups:A[g[i]][g[j]]=1
                E[i,j]=A
            for i,j,k,l in product(range(q),repeat=4):
                target=E[i,l] if j==k else [[0]*N for _ in range(N)]
                assert mm(E[i,j],E[k,l],p)==target;units+=1
            assert [[sum(E[k,k][i][j] for k in range(q))%p for j in range(N)]for i in range(N)]==eye(N)
    # Cyclic contraction identity over arbitrary A,B and telescoping residual.
    for p,b,m,r in product((2,3,5),(2,3),(2,3,4),(2,3,4,5)):
        A=[[rng.randrange(p) for k in range(b)] for i in range(m)]
        B=[[rng.randrange(p) for i in range(m)] for k in range(b)]
        M=mm(A,B,p)
        P=[[[B[k][i]*A[i][l]%p for l in range(b)]for k in range(b)]for i in range(m)]
        for I in product(range(m),repeat=r):
            J=I[1:]+I[:1];x=[M[i][j] for i,j in zip(I,J)];d=[int(i==j) for i,j in zip(I,J)]
            assert traceprod(P,I,p)==prod(x)%p;traces+=1
            rhs=sum((x[k]-d[k])*prod(x[:k])*prod(d[k+1:]) for k in range(r))%p
            assert (traceprod(P,I,p)-prod(d))%p==rhs;tel+=1
    print(f"PASS: {pivots} defect pivots, {split} split complements, {weyl} Weyl pairs, {units} matrix-unit products, {traces} cyclic trace identities and {tel} telescopes.")
if __name__=="__main__":run()
