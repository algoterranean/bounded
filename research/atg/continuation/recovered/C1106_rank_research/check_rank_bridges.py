"""Finite controls only: they do not prove an arithmetic independence result."""
from itertools import product
from random import Random
from math import prod

rng=Random(1106)
def mm(A,B,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]
def coord(U,I,p):
    return sum(prod(U[s][i][k] for s,i in enumerate(I)) for k in range(len(U[0][0])))%p
def lift(A,B,r,p):
    m,n=len(A),len(A[0])
    K=list(product(range(n),repeat=r-1))
    U=[[[prod(A[i][k] for k in ks)%p for ks in K] for i in range(m)]]
    U += [[[B[ks[s]][i] for ks in K] for i in range(m)] for s in range(r-1)]
    return U
def project(U,p):
    m,n=len(U[0]),len(U[0][0])
    return U[0], [[prod(U[s][j][k] for s in range(1,len(U)))%p for j in range(m)] for k in range(n)]
def mat(bits,m,n): return [list(bits[i*n:(i+1)*n]) for i in range(m)]
def eye(m): return [[int(i==j) for j in range(m)] for i in range(m)]
def rank(A,p):
    A=[row[:] for row in A]
    r=0
    for j in range(len(A[0])):
        if r==len(A): break
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]
        inv=pow(A[r][j],-1,p); A[r]=[(x*inv)%p for x in A[r]]
        for k in range(len(A)):
            if k!=r:
                a=A[k][j]; A[k]=[(x-a*y)%p for x,y in zip(A[k],A[r])]
        r+=1
    return r
def kernel_matrix(bits,p,q):
    n=1+q*(len(bits)+1)
    A=[]
    for j in range(q):
        row=[0]*n; row[1+j]=1; row[0]=(-int(j==0))%p; A.append(row)
    for t,b in enumerate(bits):
        for j in range(q):
            row=[0]*n; row[1+q*(t+1)+j]=1; row[1+q*t+(j-b)%q]=p-1; A.append(row)
    return A
def main():
    lifts=projs=tels=kernels=0
    # Exhaustive small matrices and arbitrary (including non-diagonal) outputs.
    for a,b in product(product(range(2),repeat=4),repeat=2):
        A,B=mat(a,2,2),mat(b,2,2); M=mm(A,B,2)
        for r in (2,3,4):
            U=lift(A,B,r,2)
            for I in product(range(2),repeat=r):
                assert coord(U,I,2)==prod(M[I[0]][i] for i in I[1:])%2
                lifts+=1
    for p,m,n,r in product((2,3,5),(2,3),(1,2,3),(2,3,4,5)):
        for _ in range(5):
            U=[[[rng.randrange(p) for k in range(n)] for i in range(m)] for s in range(r)]
            X,Y=project(U,p); M=mm(X,Y,p)
            for i,j in product(range(m),repeat=2):
                assert M[i][j]==coord(U,(i,)+(j,)*(r-1),p)
                projs+=1
            A=[[rng.randrange(p) for k in range(n)] for i in range(m)]
            B=[[rng.randrange(p) for j in range(m)] for k in range(n)]
            M=mm(A,B,p); U=lift(A,B,r,p)
            for I in product(range(m),repeat=r):
                d=[int(I[0]==j) for j in I[1:]]; x=[M[I[0]][j] for j in I[1:]]
                f=[(xx-dd)%p for xx,dd in zip(x,d)]
                rhs=sum(f[s]*prod(x[:s])*prod(d[s+1:]) for s in range(r-1))%p
                assert (coord(U,I,p)-prod(d))%p==rhs
                tels+=1
    # Genuine full rank for the deficiency-one hard matrices plus all standard
    # scalar multiples of their canonical solution (distinct p,q).
    for p,q in ((2,3),(3,2),(5,2),(7,3)):
        for N in range(6):
            for bits in product(range(2),repeat=N):
                A=kernel_matrix(bits,p,q); assert rank(A,p)==len(A)
                for s in range(p):
                    v=[s]; t=0
                    for i in range(N+1):
                        if i: t=(t+bits[i-1])%q
                        v.extend(s*int(j==t) for j in range(q))
                    assert all(sum(x*y for x,y in zip(row,v))%p==0 for row in A)
                    kernels+=1
    # Square-case obstruction for preserving an arbitrary supplied first factor.
    A=[[1,1],[0,1]]
    assert mm(A,A,2)==eye(2)
    ob=0
    for b,c in product(product(range(2),repeat=4),repeat=2):
        U=[A,mat(b,2,2),mat(c,2,2)]
        assert any(coord(U,I,2)!=int(I[0]==I[1]==I[2]) for I in product(range(2),repeat=3))
        ob+=1
    print(f"PASS: {lifts} lift coordinates, {projs} projections, {tels} residual identities, {kernels} kernel controls, {ob} square-factor obstruction cases.")
if __name__=="__main__": main()
