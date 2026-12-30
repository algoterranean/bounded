"""Uniform paid odd prime full IPS detector, original Fp equations."""
from primefield3196 import *

def ident(n):return [[int(i==j)for j in range(n)]for i in range(n)]
def mm0(A,B,p):return [[sum(a*b for a,b in zip(row,col))%p for col in zip(*B)]for row in A]
def inv0(A,p):
    n=len(A);B=[list(row)+ident(n)[i]for i,row in enumerate(A)]
    for i in range(n):
        j=next((j for j in range(i,n)if B[j][i]),None)
        if j is None:return None
        B[i],B[j]=B[j],B[i];t=pow(B[i][i],p-2,p);B[i]=[t*x%p for x in B[i]]
        for j in range(n):
            if j!=i:
                t=B[j][i];B[j]=[(a-t*b)%p for a,b in zip(B[j],B[i])]
    return [row[n:]for row in B]
def det0(A,p):
    n=len(A);B=[list(row)for row in A];s=1
    for i in range(n):
        j=next((j for j in range(i,n)if B[j][i]),None)
        if j is None:return 0
        if i!=j:B[i],B[j]=B[j],B[i];s=-s%p
        t=B[i][i];s=s*t%p;B[i]=[x*pow(t,p-2,p)%p for x in B[i]]
        for j in range(i+1,n):
            t=B[j][i];B[j]=[(a-t*b)%p for a,b in zip(B[j],B[i])]
    return s
def independent(vs,p):
    piv={};out=[]
    for j,v in enumerate(vs):
        v=list(v)
        while any(v):
            i=next(i for i,x in enumerate(v)if x)
            if i in piv:
                t=v[i];v=[(a-t*b)%p for a,b in zip(v,piv[i])]
            else:
                t=pow(v[i],p-2,p);piv[i]=[t*a%p for a in v];out.append(j);break
    return out
def slice0(T,n,a,p):
    return [[sum(a[h]*T[(i*n+j)*n+h]for h in range(n))%p for j in range(n)]for i in range(n)]
def compile_ips(T,n,k,p,avec,bvec,meta=None):
    if type(n)is not int or n<1 or len(T)!=n**3:return None
    if type(p)is not int or not 3<=p<=n or not prime(p)or any(not 0<=v<p for v in T):return None
    if type(k)is not int or k<n:return None
    c=k-n;r=(2*p-1)*c+1
    if r>n:return None
    if any(len(a)!=n or any(not 0<=v<p for v in a)for a in (avec,bvec)):return None
    A,B=slice0(T,n,avec,p),slice0(T,n,bvec,p);Ai=inv0(A,p)
    if Ai is None:return None
    H=B
    for _ in range(p-1):H=mm0(mm0(H,Ai,p),B,p)
    H=[[(x-y)%p for x,y in zip(u,v)]for u,v in zip(H,B)]
    J=independent(list(zip(*H)),p)[:r]
    if len(J)<r:return None
    I=independent([[row[j]for j in J]for row in H],p);assert len(I)==r
    scale=pow(det0([[H[i][j]for j in J]for i in I],p),p-2,p);assert scale
    nv=3*n*k;N=n**3;C=DAG(2*nv+N,p);X=C.X;Y=X[nv:nv+N];Z=X[nv+N:];con=C.const
    U=[[X[l*3*n+i]for l in range(k)]for i in range(n)]
    V=[[X[l*3*n+n+j]for j in range(n)]for l in range(k)]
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
    def eye(w):return [[C.o if i==j else C.z for j in range(w)]for i in range(w)]
    def mpow(A,e):
        B=eye(len(A))
        while e:
            if e&1:B=mm(B,A)
            e//=2
            if e:A=mm(A,A)
        return B
    def adj_det(A):
        cs=C.cp(A);J0=eye(n)
        for h in range(1,n):J0=ma(mm(A,J0),[[cs[h]if i==j else C.z for j in range(n)]for i in range(n)])
        if (n-1)%2:J0=sm(con[-1],J0)
        return J0,C.neg(cs[-1])if n%2 else cs[-1]
    At,Bt=sl(t),sl(z);A1,B1=shift(At,avec),shift(Bt,bvec)
    ad1,d1=adj_det(A1);Nexp=2*(p-1);mexp=(p-2)*(p-1)
    H1=ms(sm(C.power(d1,p-1),mm(B1,mpow(mm(ad1,B1),p-1))),sm(C.power(d1,Nexp),B1))
    ad,de=adj_det(At);W=mm(mm(V,ad),U)
    S=ma(sm(de,W),mm(rdiag(W,zt),W));SE=rdiag(S,z)
    main=ms(mm(mm(rdiag(U,z),mpow(SE,p-1)),V),sm(C.power(de,Nexp),Bt))
    q1=sm(C.power(de,Nexp),sl([C.mul(e,C.power(a,mexp))for e,a in zip(zz,t)]))
    K=[C.sum(C.power(a,p-2+j*(p-1))for j in range(p-3))for a in t]
    q2=sm(C.power(de,Nexp),sl([C.mul(C.mul(e,b),v)for e,b,v in zip(z,K,zt)]))
    q3=sm(C.power(de,Nexp-1),mm(mm(rdiag(U,z),rdiag(W,zt)),V))
    corrected=ms(ms(ms(main,q1),q2),q3)
    def minor(A):return C.det([[A[i][j]for j in J]for i in I])
    out=C.mul(con[scale],C.sub(minor(H1),minor(corrected)));C.g(2,out,C.z)
    pkt=choose(C.G,2*nv+N,p,n);parsed=parse(pkt,2*nv+N,p,n);assert parsed
    if meta is not None:meta.update(gates=len(C.G),degree=parsed[2],field=len(parsed[1])-1,minor=r,rows=I,cols=J)
    return pkt
def compile_paid(Twire,n,Pwire,Kwire,Awire,Bwire,meta=None):
    z=instance_paid(Twire,n,Pwire,Kwire)
    if z is None or not Awire or not Bwire or Awire[-1]!=1 or Bwire[-1]!=1:return None
    T,p,k=z;A,B=decode_digits(Awire[:-1],p),decode_digits(Bwire[:-1],p)
    if A is None or B is None:return None
    return compile_ips(T,n,k,p,A,B,meta)
