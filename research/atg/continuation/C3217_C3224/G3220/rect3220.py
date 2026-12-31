"""Original tensor factor equations to explicit rectangular left-inverse source."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3193_C3200'/'G3196'))
from primeips3196 import *
def eye(n):return ident(n)
def mm(A,B,p):return mm0(A,B,p)
def sub(A,B,p):return [[(a-b)%p for a,b in zip(x,y)]for x,y in zip(A,B)]
def add(A,B,p):return [[(a+b)%p for a,b in zip(x,y)]for x,y in zip(A,B)]
def zeros(a,b):return [[0]*b for _ in range(a)]
def power(A,e,p):
    o=eye(len(A))
    for i in range(e):o=mm(o,A,p)
    return o

def actual_source(T,n,k,p,am,bm,r=None):
    """Return an actual finite-field gate ledger, not an EF proof.
    r=pc+1 for the guarded contradiction; small legal r allowed for controls."""
    if len(T)!=n**3 or not 2<=p<=n or not prime(p) or k<n:return None
    A,B=slice0(T,n,am,p),slice0(T,n,bm,p);Ai=inv0(A,p)
    if Ai is None:return None
    C0=mm(Ai,B,p);H=sub(power(C0,p,p),C0,p)
    r=p*(k-n)+1 if r is None else r
    if not 1<=r<=n:return None
    J=independent(list(zip(*H)),p)[:r]
    if len(J)<r:return None
    I=independent([[row[j]for j in J]for row in H],p)[:r]
    K=inv0([[H[i][j]for j in J]for i in I],p);assert K is not None
    L0=[[K[i][I.index(j)]if j in I else 0 for j in range(n)]for i in range(r)]
    CJ=[[int(i==j)for j in J]for i in range(n)]
    assert mm(mm(L0,H,p),CJ,p)==eye(r)
    nv=3*n*k;DAG0=DAG(nv,p);G=DAG0;X=G.X;con=G.const
    def q(M):return [[con[x]for x in row]for row in M]
    def mul(A,B):return [[G.dot(row,col)for col in zip(*B)]for row in A]
    def plus(A,B):return [[G.add(a,b)for a,b in zip(x,y)]for x,y in zip(A,B)]
    def minus(A,B):return [[G.sub(a,b)for a,b in zip(x,y)]for x,y in zip(A,B)]
    def diag(v):return [[v[i]if i==j else G.z for j in range(len(v))]for i in range(len(v))]
    def cpow(A,e):
        o=q(eye(len(A)))
        for j in range(e):o=mul(o,A)
        return o
    U=[[X[3*n*l+i]for l in range(k)]for i in range(n)]
    V=[[X[3*n*l+n+j]for j in range(n)]for l in range(k)]
    t=[G.sum(G.mul(con[am[h]],X[3*n*l+2*n+h])for h in range(n))for l in range(k)]
    z=[G.sum(G.mul(con[bm[h]],X[3*n*l+2*n+h])for h in range(n))for l in range(k)]
    Dt,Et=diag(t),diag(z)
    F=mul(Dt,V);S=mul(q(Ai),U);Q=minus(q(eye(k)),mul(F,S))
    C=q(C0);L=diag([G.mul(G.power(a,p-2),b)for a,b in zip(t,z)])
    M=diag([G.neg(G.power(a,p-1))for a in t])
    EV=mul(Et,V)
    Rs=[mul(EV,minus(cpow(C,p-1),q(eye(n))))]+[mul(EV,cpow(C,p-1-j))for j in range(1,p)]
    Ts=[mul(mul(S,cpow(L,j)),M)for j in range(p)]
    hsum=q(zeros(n,n))
    for T0,R0 in zip(Ts,Rs):hsum=plus(hsum,mul(mul(T0,Q),R0))
    W=[];Wl=[[]for _ in range(r+p*n)]
    for j in range(p):
        Rj=mul(mul(Q,Rs[j]),q(CJ))
        W += [row+sum((F[i]if a==j else [G.z]*n for a in range(p)),[])for i,row in enumerate(Rj)]
        Lj=mul(mul(q(L0),Ts[j]),Q)
        for i in range(r):Wl[i]+=Lj[i]
        for a in range(p):
            for i in range(n):Wl[r+a*n+i]+=(S[i]if a==j else [G.z]*k)
    # Exact original tensor coordinate residual/field lanes, same order as G3196.
    eq=[]
    for i,j,h in product(range(n),repeat=3):
        eq.append(G.sub(con[T[(i*n+j)*n+h]],G.sum(G.mul(G.mul(X[3*n*l+i],X[3*n*l+n+j]),X[3*n*l+2*n+h])for l in range(k))))
    eq += [G.sub(G.power(x,p),x)for x in X]
    Wprod=mul(Wl,W)
    return G,dict(W=W,L=Wl,product=Wprod,F=F,S=S,Q=Q,T=Ts,R=Rs,Hsum=hsum,eq=eq,C=C,U=U,V=V,D=Dt,E=Et,LL=L,M=M),dict(r=r,n=n,k=k,p=p,I=I,J=J,A=A,B=B,Ai=Ai,H=H,L0=L0,CJ=CJ)

def eval_all(G,x,F):
    v=[]
    for op,a,b in G.G:v.append(a if op==0 else x[a]if op==1 else F.add(v[a],v[b])if op==2 else F.mul(v[a],v[b]))
    return v

def values(M,v):return [[v[j]for j in row]for row in M]

def shrink(W,L,p):
    """One deterministic finite-field elimination step, actual maintained LW."""
    m=len(W);a=len(W[0]);assert m and a and len(L)==a and all(len(row)==m for row in L)
    u=next((i for i in range(m)if W[i][0]),None)
    if u is None:return None
    W=[row[:]for row in W];L=[row[:]for row in L]
    W[0],W[u]=W[u],W[0]
    for row in L:row[0],row[u]=row[u],row[0]
    inv=pow(W[0][0],p-2,p)
    c=[0]+[W[0][j]*inv%p for j in range(1,a)]
    W2=[[row[0]]+[(row[j]-row[0]*c[j])%p for j in range(1,a)]for row in W]
    # E=I-e0*c^T; E^-1=I+e0*c^T, c0=0. Modify left-inverse row0 only.
    L2=[[(L[0][j]+sum(c[i]*L[i][j]for i in range(1,a)))%p for j in range(m)]]+L[1:]
    assert W2[0][1:]==[0]*(a-1)
    return W2,L2,[row[1:]for row in W2[1:]],[row[1:]for row in L2[1:]],c,u

def gate_rows(G,eq):
    """Native one-hot field gate CNF for actual original residuals. No W'L=I assertion.
       Returns ordinary signed 1-index clauses, all gate atoms paid."""
    p=G.p
    z=lambda i,v:1+p*i+v
    for i,(op,a,b)in enumerate(G.G):
        yield tuple(z(i,j)for j in range(p))
        for j in range(p):
            for h in range(j+1,p):yield (-z(i,j),-z(i,h))
        if op==0:yield (z(i,a),)
        elif op>=2:
            for j,h in product(range(p),repeat=2):
                v=(j+h)%p if op==2 else j*h%p
                yield (-z(a,j),-z(b,h),z(i,v))
    for i in eq:yield (z(i,0),)
