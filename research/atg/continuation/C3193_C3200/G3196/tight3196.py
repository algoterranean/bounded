from primeips3196 import *
def compile_tight(T,n,k,p,avec,bvec,meta=None):
    if type(n)is not int or n<1 or len(T)!=n**3:return None
    if type(p)is not int or not 2<=p<=n or not prime(p)or any(not 0<=v<p for v in T):return None
    if type(k)is not int or k<n:return None
    c=k-n;r=p*c+1
    if r>n:return None
    if any(len(a)!=n or any(not 0<=v<p for v in a)for a in (avec,bvec)):return None
    A,B=slice0(T,n,avec,p),slice0(T,n,bvec,p);Ai=inv0(A,p)
    if Ai is None:return None
    H=B
    for _ in range(p-1):H=mm0(mm0(H,Ai,p),B,p)
    delta0=det0(A,p)
    H=[[(delta0*(x-y))%p for x,y in zip(u,v)]for u,v in zip(H,B)]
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
    ad1,d1=adj_det(A1)
    H1=ms(sm(d1,mm(B1,mpow(mm(ad1,B1),p-1))),sm(C.power(d1,p),B1))
    ad,de=adj_det(At);W=mm(mm(V,ad),U);Cnum=mm(ad,Bt)
    H0=ms(sm(de,mm(Bt,mpow(Cnum,p-1))),sm(C.power(de,p),Bt))
    # ZL = D^{p(p−2)} ZE + E K(D) ZD, exact diagonal Frobenius error.
    K=[C.sum(C.power(a,p-3+j*(p-1))for j in range(p-2))for a in t]
    ZL=[C.add(C.mul(C.power(a,p*(p-2)),e),C.mul(C.mul(b,h),v))for a,e,b,h,v in zip(t,zz,z,K,zt)]
    q0=sm(C.power(de,p),sl([C.mul(a,b)for a,b in zip(ZL,t)]))
    # Displacement correction scaled by δ^p: sum p terms minus j=0
    # low-rank subtraction. All powers of δ nonnegative.
    L=[C.mul(C.power(a,p-2),b)for a,b in zip(t,z)]
    WEV=mm(rdiag(W,z),V);ZDWEV=ldiag(zt,WEV)
    corr=[[C.z]*n for _ in range(n)]
    for j in range(p):
        left=mm(U,ldiag([C.power(a,j)for a in L],ZDWEV))
        term=sm(C.power(de,j),mm(left,mpow(Cnum,p-1-j)))
        corr=ma(corr,term)
    corr=ms(corr,sm(C.power(de,p-1),mm(U,ZDWEV)))
    corrected=ma(ms(H0,q0),corr)
    def minor(A):return C.det([[A[i][j]for j in J]for i in I])
    out=C.mul(con[scale],C.sub(minor(H1),minor(corrected)));C.g(2,out,C.z)
    pkt=choose(C.G,2*nv+N,p,n);parsed=parse(pkt,2*nv+N,p,n);assert parsed
    if meta is not None:meta.update(gates=len(C.G),degree=parsed[2],field=len(parsed[1])-1,minor=r,rows=I,cols=J)
    return pkt
def compile_tight_paid(Twire,n,Pwire,Kwire,Awire,Bwire,meta=None):
    z=instance_paid(Twire,n,Pwire,Kwire)
    if z is None or not Awire or not Bwire or Awire[-1]!=1 or Bwire[-1]!=1:return None
    T,p,k=z;A,B=decode_digits(Awire[:-1],p),decode_digits(Bwire[:-1],p)
    if A is None or B is None:return None
    return compile_tight(T,n,k,p,A,B,meta)
