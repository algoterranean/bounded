"""Branch-free F3 full IPS detector/compiler; exact F3 coordinate equations
and cubic field-error lane; no GF2 Boolean packet reuse."""
from fieldips3188 import *

def ident(n):return [[int(i==j)for j in range(n)]for i in range(n)]
def mm3(A,B):return [[sum(a*b for a,b in zip(row,col))%3 for col in zip(*B)]for row in A]
def inv3(A):
    n=len(A);B=[list(row)+ident(n)[i]for i,row in enumerate(A)]
    for i in range(n):
        j=next((j for j in range(i,n)if B[j][i]),None)
        if j is None:return None
        B[i],B[j]=B[j],B[i];t=B[i][i];B[i]=[t*x%3 for x in B[i]]
        for j in range(n):
            if j!=i:
                t=B[j][i];B[j]=[(a-t*b)%3 for a,b in zip(B[j],B[i])]
    return [row[n:]for row in B]
def det3(A):
    n=len(A);B=[list(row)for row in A];s=1
    for i in range(n):
        j=next((j for j in range(i,n)if B[j][i]),None)
        if j is None:return 0
        if i!=j:B[i],B[j]=B[j],B[i];s=-s%3
        t=B[i][i];s=s*t%3;B[i]=[x*t%3 for x in B[i]]
        for j in range(i+1,n):
            t=B[j][i];B[j]=[(a-t*b)%3 for a,b in zip(B[j],B[i])]
    return s
def independent(vs):
    piv={};out=[]
    for j,v in enumerate(vs):
        v=list(v)
        while any(v):
            i=next(i for i,x in enumerate(v)if x)
            if i in piv:
                t=v[i];v=[(a-t*b)%3 for a,b in zip(v,piv[i])]
            else:
                t=v[i];piv[i]=[t*a%3 for a in v];out.append(j);break
    return out
def slice3(T,n,a):
    return [[sum(a[h]*T[(i*n+j)*n+h]for h in range(n))%3 for j in range(n)]for i in range(n)]
def compile_ips(T,n,k,avec,bvec,meta=None):
    if type(n)is not int or n<1 or len(T)!=n**3 or any(v not in (0,1,2)for v in T):return None
    if type(k)is not int or k<n:return None
    c=k-n;r=5*c+1
    if r>n:return None
    if any(len(a)!=n or any(v not in (0,1,2)for v in a)for a in (avec,bvec)):return None
    A,B=slice3(T,n,avec),slice3(T,n,bvec);Ai=inv3(A)
    if Ai is None:return None
    # δ^4=1 over nonzero F3. B (A^-1 B)^2−B.
    M=mm3(mm3(mm3(mm3(B,Ai),B),Ai),B)
    H=[[(x-y)%3 for x,y in zip(u,v)]for u,v in zip(M,B)]
    J=independent(list(zip(*H)))[:r]
    if len(J)<r:return None
    I=independent([[row[j]for j in J]for row in H]);assert len(I)==r
    scale=det3([[H[i][j]for j in J]for i in I]);assert scale in (1,2) # inverse itself
    nv=3*n*k;N=n**3;C=DAG(2*nv+N);X=C.X;Y=X[nv:nv+N];Z=X[nv+N:]
    U=[[X[l*3*n+i]for l in range(k)]for i in range(n)]
    V=[[X[l*3*n+n+j]for j in range(n)]for l in range(k)]
    con=(C.z,C.o,C.two)
    def coeff(a,lane):return [C.sum(C.mul(con[a[h]],lane[3*n*l+2*n+h])for h in range(n))for l in range(k)]
    t,z=coeff(avec,X),coeff(bvec,X);zt,zz=coeff(avec,Z),coeff(bvec,Z)
    def mm(A,B):return [[C.dot(row,col)for col in zip(*B)]for row in A]
    def ma(A,B):return [[C.add(a,b)for a,b in zip(u,v)]for u,v in zip(A,B)]
    def ms(A,B):return [[C.sub(a,b)for a,b in zip(u,v)]for u,v in zip(A,B)]
    def sm(t,A):return [[C.mul(t,a)for a in row]for row in A]
    def rdiag(A,t):return [[C.mul(a,v)for a,v in zip(row,t)]for row in A]
    def ldiag(t,A):return [[C.mul(s,a)for a in row]for s,row in zip(t,A)]
    def sl(t):return mm(rdiag(U,t),V)
    def shift(A,a):return [[C.add(A[i][j],C.sum(C.mul(con[a[h]],Y[(i*n+j)*n+h])for h in range(n)))for j in range(n)]for i in range(n)]
    def adj_det(A):
        p=C.cp(A);J0=[[C.o if i==j else C.z for j in range(n)]for i in range(n)]
        for h in range(1,n):
            J0=ma(mm(A,J0),[[p[h]if i==j else C.z for j in range(n)]for i in range(n)])
        # adj(A)=(-1)^(n−1) Horner; det(A)=(-1)^n last coefficient.
        if (n-1)%2:J0=sm(C.two,J0)
        det=C.neg(p[-1])if n%2 else p[-1]
        return J0,det
    def pow4(x):
        y=C.mul(x,x);return C.mul(y,y)
    At,Bt=sl(t),sl(z);A1,B1=shift(At,avec),shift(Bt,bvec)
    ad1,de1=adj_det(A1);p=mm(B1,ad1)
    H1=ms(sm(C.mul(de1,de1),mm(mm(p,p),B1)),sm(pow4(de1),B1))
    ad,de=adj_det(At);W=mm(mm(V,ad),U)
    S=ma(sm(de,W),mm(rdiag(W,zt),W))
    # E(S E)^2−δ^4 E−δ^4 ZE D²−δ³ E W ZD.
    SE=rdiag(S,z);K1=mm(ldiag(z,mm(SE,SE)),V)
    main=ms(mm(U,K1),sm(pow4(de),Bt))
    ZE2=[C.mul(e,C.mul(a,a))for e,a in zip(zz,t)]
    q1=sm(pow4(de),sl(ZE2))
    q2=sm(C.mul(de,C.mul(de,de)),mm(rdiag(U,z),mm(rdiag(W,zt),V)))
    corrected=ms(ms(main,q1),q2)
    def minor(A):return C.det([[A[i][j]for j in J]for i in I])
    out=C.mul(con[scale],C.sub(minor(H1),minor(corrected)))
    C.g(4,out,C.z)
    pkt=choose(C.G,2*nv+N);parsed=parse(pkt,2*nv+N);assert parsed
    if meta is not None:meta.update(gates=len(C.G),degree=parsed[2],field=len(parsed[1])-1,minor=r,rows=I,cols=J)
    return pkt

def compile_paid(Twire,n,Kwire,Awire,Bwire):
    if not Twire or not Awire or not Bwire or any(w[-1]!=1 for w in (Twire,Awire,Bwire)):return None
    if not Kwire or any(b!=1 for b in Kwire):return None
    T,A,B=(untrits(w[:-1])for w in (Twire,Awire,Bwire))
    if any(x is None for x in (T,A,B)):return None
    return compile_ips(T,n,len(Kwire)-1,A,B)
