"""Finite controls for genuine transverse Segre pencils (not a proof)."""
from itertools import product
from random import Random
import sympy as sp

x = sp.Symbol("x")
rng = Random(955)
counts = {"pencil": 0, "field_point": 0, "prefix_support": 0,
          "irreducibility": 0, "simple_roots": 0}

def matmul(A, B, p):
    return [[sum(a*b for a,b in zip(row,col)) % p for col in zip(*B)] for row in A]

def companion(P, L, p):
    c = [[0]*L for _ in range(L)]
    for i in range(L-1): c[i][i+1] = 1
    for i in range(L): c[-1][i] = -int(P.nth(i)) % p
    return c

def field(f, p):
    d=f.degree(); coeff=[int(f.nth(i))%p for i in range(d)]
    zero=(0,)*d; one=(1,)+(0,)*(d-1)
    def add(a,b): return tuple((i+j)%p for i,j in zip(a,b))
    def sub(a,b): return tuple((i-j)%p for i,j in zip(a,b))
    def scl(a,k): return tuple(i*k%p for i in a)
    def mul(a,b):
        v=[0]*(2*d-1)
        for i,ai in enumerate(a):
            for j,bj in enumerate(b): v[i+j]=(v[i+j]+ai*bj)%p
        for i in range(2*d-2,d-1,-1):
            for j in range(d): v[i-d+j]=(v[i-d+j]-v[i]*coeff[j])%p
        return tuple(v[:d])
    lam=((-coeff[0])%p,) if d==1 else (0,1)+(0,)*(d-2)
    return zero,one,lam,add,sub,scl,mul

def poly(p,*terms):
    return sp.Poly(sum(c*x**i for i,c in terms),x,modulus=p)

for p,q,N in product((2,3,5),(2,3),(1,2,3)):
    if p==q: continue
    L=max(3,q*(N+1))
    while L%p!=1: L+=1
    f1=poly(p,(L,1),(0,-1))
    f2=poly(p,(L,1),(0,-2)) if p!=2 else poly(p,(L,1),(1,1),(0,1))
    assert f1.gcd(f2).degree()==0
    assert f1.gcd(f1.diff()).degree()==0 and f2.gcd(f2.diff()).degree()==0
    C1,C2=companion(f1,L,p),companion(f2,L,p)
    C=[C1[i]+[(b-a)%p for a,b in zip(C1[i],C2[i])] for i in range(L)] + [[0]*L+row for row in C2]
    n=2*L
    char=sp.Poly(sp.Matrix(C).charpoly(x).as_expr(),x,modulus=p)
    assert char==f1*f2
    counts["simple_roots"]+=1
    factorlists=[F.factor_list()[1] for F in (f1,f2)]
    for list_ in factorlists:
        for f,m in list_:
            assert m==1 and f.is_irreducible
            ti=sp.rem(sp.Poly(x,x,modulus=p),f)
            t0=ti
            for i in range(1,f.degree()+1):
                ti=sp.rem(ti**p,f)
                if i<=f.degree()//2:
                    G,H,R=sp.gcdex(f,ti-t0)
                    assert G*f+H*(ti-t0)==R and R.degree()==0
            assert ti==t0
            counts["irreducibility"]+=1
    for X in product((0,1),repeat=N):
        B=[[int(i==j) for j in range(n)] for i in range(n)]
        B[L][0]=(-1)%p
        for offset in (0,L):
            for t,xt in enumerate(X):
                for r in range(q): B[offset+(t+1)*q+r][offset+t*q+(r-xt)%q]=(-1)%p
        A=matmul(C,B,p)
        assert all(B[i][i]==1 and all(B[i][j]==0 for j in range(i+1,n)) for i in range(n))
        counts["pencil"]+=1
        for typ,list_ in enumerate(factorlists):
            for f,_ in list_:
                zero,one,lam,add,sub,scl,mul=field(f,p)
                # Nonzero projective scaling, including nonconstant extension coordinates.
                s=tuple(rng.randrange(p) for _ in range(f.degree()))
                if s==zero: s=one
                a=[s]
                for j in range(L-1): a.append(mul(a[-1],lam))
                W=a+(a if typ else [zero]*L)
                def apply(M,v):
                    out=[]
                    for row in M:
                        z=zero
                        for k,coef in enumerate(row):
                            if coef: z=add(z,scl(v[k],coef))
                        out.append(z)
                    return out
                assert apply(C,W)==[mul(w,lam) for w in W]
                # Independent triangular solve by row order.
                V=[]
                for i,row in enumerate(B):
                    v=W[i]
                    for j in range(i):
                        if row[j]: v=sub(v,scl(V[j],row[j]))
                    V.append(v)
                assert apply(B,V)==W
                assert apply(A,V)==[mul(w,lam) for w in apply(B,V)]
                WW=apply(B,V)
                isfirst=all(w==zero for w in WW[L:])
                assert isfirst==(typ==0)
                D=V[L:] if isfirst else [sub(b,a) for a,b in zip(V[:L],V[L:])]
                r=0
                for t in range(N+1):
                    assert [D[q*t+j]!=zero for j in range(q)]==[j==r for j in range(q)]
                    counts["prefix_support"]+=1
                    if t<N: r=(r+X[t])%q
                counts["field_point"]+=1
print("PASS",counts)
