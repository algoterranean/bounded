"""Fixed-additive-defect full circuit IPS via paid truncated Boolean
determinant interpolation; actual original ROOT3063 packet."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3161_C3168/G3164'))
from saturated3164 import S,R,P,identity,binary_inv,basis,matrix_mul,sx
class Smart(S.DAG):
    def __init__(self,n):
        super().__init__(n);self.memo={}
    def add(self,a,b):
        if a==self.z:return b
        if b==self.z:return a
        if a==b:return self.z
        key=(3,min(a,b),max(a,b))
        if key not in self.memo:self.memo[key]=self.g(*key)
        return self.memo[key]
    def mul(self,a,b):
        if a==self.z or b==self.z:return self.z
        if a==self.o:return b
        if b==self.o:return a
        key=(4,min(a,b),max(a,b))
        if key not in self.memo:self.memo[key]=self.g(*key)
        return self.memo[key]
def ind(vs):
    return S.env['independent'](vs)
def slice_combo(T,n,hs):
    return [[sx(T[(i*n+j)*n+h]for h in hs)for j in range(n)]for i in range(n)]
def block(A,B,D):
    return [a+b for a,b in zip(A,B)]+[b+d for b,d in zip(B,D)]
def compile_defect(T,n,k,aslices,bslices,meta=None):
    if type(n)is not int or n<1 or len(T)!=n**3 or any(v not in (0,1)for v in T):return None
    if not isinstance(k,int) or k<n:return None
    c=k-n;size=n+2*c+1
    if size>2*n:return None
    for hs in (aslices,bslices):
        if not hs or len(set(hs))!=len(hs) or any(type(h)is not int or not 0<=h<n for h in hs):return None
    A=slice_combo(T,n,aslices);Ai=binary_inv(A)
    if Ai is None:return None
    T0=bytes(sx(Ai[i][l]*T[(l*n+j)*n+h]for l in range(n))for i,j,h in product(range(n),repeat=3))
    B0=slice_combo(T0,n,bslices);L0=block(identity(n),B0,B0)
    J=ind(list(zip(*L0)))[:size]
    if len(J)<size:return None
    I=ind([[row[j]for j in J]for row in L0]);assert len(I)==size
    assert binary_inv([[L0[i][j]for j in J]for i in I]) is not None
    nv=3*n*k;N=n**3;C=Smart(2*nv+N);X=C.X;Y=X[nv:nv+N];Z=X[nv+N:]
    U=[[X[l*3*n+i]for l in range(k)]for i in range(n)]
    V=[[X[l*3*n+n+j]for j in range(n)]for l in range(k)]
    def coeff(hs,lane):return [C.sum(lane[3*n*l+2*n+h]for h in hs)for l in range(k)]
    t,z=coeff(aslices,X),coeff(bslices,X);zt,zz=coeff(aslices,Z),coeff(bslices,Z)
    def sl(t):
        return [[C.sum(C.mul(C.mul(U[i][l],t[l]),V[l][j])for l in range(k))for j in range(n)]for i in range(n)]
    def shift(A,hs):
        return [[C.add(A[i][j],C.sum(Y[(i*n+j)*n+h]for h in hs))for j in range(n)]for i in range(n)]
    def minor(A,B,D):
        L=block(A,B,D);return C.det([[L[i][j]for j in J]for i in I])
    B=sl(z);B1=shift(B,bslices)
    cache={}
    def get(p):
        if p not in cache:
            tp=[C.o if a else C.z for a in p]+t[len(p):]
            A=sl(tp);f=C.det(A)if p.count(0)<=c else C.z
            g=minor(A,B,B);cache[p]=(A,f,g)
        return cache[p]
    A,f,g=get(())
    A1=shift(A,aslices);target=C.mul(C.det(A1),minor(A1,B1,B1))
    terms=[target,C.mul(f,g)];stats=[0,0,0]
    def walk(p,I0):
        if p.count(0)>c:
            stats[2]+=1;return
        if len(p)==k:
            stats[1]+=1
            A,f,g=get(p)
            error=sl([zz[l] if p[l]else C.z for l in range(k)])
            D=[[C.add(B[i][j],error[i][j])for j in range(n)]for i in range(n)]
            terms.append(C.mul(C.mul(I0,f),C.add(g,minor(A,B,D))))
            return
        stats[0]+=1
        j=len(p);p0=p+(0,);p1=p+(1,)
        _,f0,g0=get(p0);_,f1,g1=get(p1)
        terms.append(C.mul(C.mul(C.mul(I0,zt[j]),C.add(f0,f1)),C.add(g0,g1)))
        walk(p0,C.mul(I0,C.add(C.o,t[j])));walk(p1,C.mul(I0,t[j]))
    walk((),C.o)
    out=C.sum(terms);C.g(3,out,C.z)
    q=S.choose_field(C.G);assert S.parse_packet(q,(n,n,n),k)
    # Actual original proof transport from normalized tensor.
    pkt=S.env['pullback']((n,n,n),k,(Ai,identity(n),identity(n)),q)
    assert pkt and S.parse_packet(pkt,(n,n,n),k)
    if meta is not None:meta.update(nodes=stats[0],good=stats[1],bad=stats[2],inner_gates=len(C.G),minor=size,rows=I,cols=J)
    return pkt
