"""Polynomial full original IPS for any defect c with actual invertible
slice A and rank(B A^-1 B+B)>2c. Fraction-free determinant circuit."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3169_C3176/G3172'))
from defectips3172 import Smart,S,R,P,slice_combo,ind
from saturated3164 import binary_inv,matrix_mul,identity,sx

def compile_minor(T,n,k,aslices,bslices,meta=None):
    if type(n)is not int or n<1 or len(T)!=n**3 or any(v not in (0,1)for v in T):return None
    if type(k)is not int or k<n:return None
    c=k-n;r=2*c+1
    if r>n:return None
    for hs in (aslices,bslices):
        if not hs or any(type(h)is not int or not 0<=h<n for h in hs)or len(set(hs))!=len(hs):return None
    A=slice_combo(T,n,aslices);Ai=binary_inv(A)
    if Ai is None:return None
    B=slice_combo(T,n,bslices)
    mm=lambda A,B:matrix_mul(A,B,lambda a,b:a&b)
    H0=[[x^y for x,y in zip(u,v)]for u,v in zip(mm(mm(B,Ai),B),B)]
    J=ind(list(zip(*H0)))[:r]
    if len(J)<r:return None
    I=ind([[row[j]for j in J]for row in H0]);assert len(I)==r
    assert binary_inv([[H0[i][j]for j in J]for i in I])is not None
    nv=3*n*k;N=n**3;C=Smart(2*nv+N);X=C.X;Y=X[nv:nv+N];Z=X[nv+N:]
    U=[[X[l*3*n+i]for l in range(k)]for i in range(n)]
    V=[[X[l*3*n+n+j]for j in range(n)]for l in range(k)]
    def coeff(hs,lane):return [C.sum(lane[3*n*l+2*n+h]for h in hs)for l in range(k)]
    t,z=coeff(aslices,X),coeff(bslices,X);zt,zz=coeff(aslices,Z),coeff(bslices,Z)
    def sl(t):return [[C.sum(C.mul(C.mul(U[i][l],t[l]),V[l][j])for l in range(k))for j in range(n)]for i in range(n)]
    def shift(A,hs):return [[C.add(A[i][j],C.sum(Y[(i*n+j)*n+h]for h in hs))for j in range(n)]for i in range(n)]
    def mm(A,B):return [[C.dot(row,col)for col in zip(*B)]for row in A]
    def ma(A,B):return [[C.add(a,b)for a,b in zip(u,v)]for u,v in zip(A,B)]
    def sm(t,A):return [[C.mul(t,a)for a in row]for row in A]
    def rdiag(A,t):return [[C.mul(a,v)for a,v in zip(row,t)]for row in A]
    def ldiag(t,A):return [[C.mul(s,a)for a in row]for s,row in zip(t,A)]
    def adj_det(A):
        p=C.cp(A);assert len(p)==n+1
        J0=[[C.o if i==j else C.z for j in range(n)]for i in range(n)]
        for h in range(1,n):
            J0=ma(mm(A,J0),[[p[h]if i==j else C.z for j in range(n)]for i in range(n)])
        return J0,p[-1]
    def dh(A,B):
        adj,det=adj_det(A)
        H=sm(det,ma(mm(mm(B,adj),B),sm(det,B)))
        return H,adj,det
    At,Bt=sl(t),sl(z);A1,B1=shift(At,aslices),shift(Bt,bslices)
    H1,_,_=dh(A1,B1);H,adj,det=dh(At,Bt)
    W=mm(mm(V,adj),U)
    # Boolean correction U[δ² ZE + E W ZD W E]V.
    K1=sm(C.mul(det,det),sl(zz))
    left=mm(rdiag(U,z),W)
    right=mm(W,ldiag(z,V))
    K2=mm(rdiag(left,zt),right)
    corrected=ma(H,ma(K1,K2))
    def minor(A):return C.det([[A[i][j]for j in J]for i in I])
    out=C.add(minor(H1),minor(corrected));C.g(3,out,C.z)
    pkt=S.choose_field(C.G)
    q=S.parse_packet(pkt,(n,n,n),k);assert q
    if meta is not None:meta.update(gates=len(C.G),degree=R.syn_degree(C.G),field=q[2],minor=r,rows=I,cols=J)
    return pkt
