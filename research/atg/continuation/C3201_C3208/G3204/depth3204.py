"""Unbounded-fanin exact clow ABP blocks and tight IPS staged compiler."""
from pathlib import Path
import sys,math
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3193_C3200'/'G3196'))
from primeips3196 import *

class Wide:
    def __init__(self,n,p):
        self.p=p;self.G=[];self.depths=[];self.memo={}
        self.const=[self.g(0,a)for a in range(p)];self.z=self.const[0];self.o=self.const[1]
        self.X=[self.g(1,j)for j in range(n)]
    def g(self,op,*a):
        a=tuple(a)
        key=(op,a)
        if key in self.memo:return self.memo[key]
        i=len(self.G);self.memo[key]=i;self.G.append(key)
        self.depths.append(0 if op<2 else 1+max(self.depths[x]for x in a));return i
    def sum(self,L):
        a=tuple(sorted(x for x in L if x!=self.z))
        return self.z if not a else a[0]if len(a)==1 else self.g(2,*a)
    def prod(self,L):
        a=tuple(sorted(L))
        if self.z in a:return self.z
        a=tuple(x for x in a if x!=self.o)
        return self.o if not a else a[0]if len(a)==1 else self.g(3,*a)
    def add(self,a,b):return self.sum((a,b))
    def mul(self,a,b):return self.prod((a,b))
    def neg(self,a):return self.mul(self.const[-1],a)
    def sub(self,a,b):return self.add(a,self.neg(b))
    def dot(self,A,B):return self.sum(self.mul(a,b)for a,b in zip(A,B))
    def power(self,a,e):return self.prod([a]*e)
    def det(self,M):
        n=len(M)
        if not n:return self.o
        # Vertices (clow head, current vertex), plus terminal. A closure
        # contributes one minus sign, and may choose any larger next head.
        S=[(h,v)for h in range(n)for v in range(h,n)];end=None
        edges={end:[]}
        for h,v in S:
            a=[((h,w),M[v][w])for w in range(h+1,n)]
            a += [((j,j),self.neg(M[v][h]))for j in range(h+1,n)]
            a += [(end,self.neg(M[v][h]))]
            edges[h,v]=[(j,w)for j,w in a if w!=self.z]
        # Each block transition is a single sum of products of edge labels.
        b=math.isqrt(n-1)+1
        lens=[min(b,n-j)for j in range(0,n,b)]
        block={}
        def transitions(start,l):
            key=(start,l)
            if key in block:return block[key]
            terms={}
            def walk(v,ws):
                if len(ws)==l:
                    terms.setdefault(v,[]).append(self.prod(ws));return
                for t,w in edges[v]:walk(t,ws+(w,))
            walk(start,())
            block[key]={v:self.sum(ts)for v,ts in terms.items()}
            return block[key]
        # Enumerate only block-boundary paths, NOT length-n individual paths.
        terms=[]
        def path(v,j,ws):
            if j==len(lens):
                if v is end:terms.append(self.prod(ws))
                return
            for t,w in transitions(v,lens[j]).items():
                if w!=self.z:path(t,j+1,ws+(w,))
        for h in range(n):path((h,h),0,())
        d=self.sum(terms)
        return self.neg(d)if n%2 else d
    def matrix_power(self,A,e):
        n=len(A)
        if not e:return [[self.o if i==j else self.z for j in range(n)]for i in range(n)]
        b=math.isqrt(e-1)+1
        lens=[min(b,e-j)for j in range(0,e,b)]
        block={}
        def factor(i,j,l):
            key=(i,j,l)
            if key not in block:
                terms=[]
                for xs in product(range(n),repeat=l-1):
                    path=(i,)+xs+(j,)
                    terms.append(self.prod(A[u][v]for u,v in zip(path,path[1:])))
                block[key]=self.sum(terms)
            return block[key]
        def entry(i,j):
            terms=[]
            for xs in product(range(n),repeat=len(lens)-1):
                path=(i,)+xs+(j,)
                terms.append(self.prod(factor(u,v,l)for u,v,l in zip(path,path[1:],lens)))
            return self.sum(terms)
        return [[entry(i,j)for j in range(n)]for i in range(n)]
    def adj_det(self,A):
        n=len(A)
        return [[self.neg(d)if (i+j)%2 else d for j in range(n)
             for d in [self.det([[A[r][s]for s in range(n)if s!=i]
                                 for r in range(n)if r!=j])]]
             for i in range(n)],self.det(A)
    def lower(self,out):
        D=DAG(len(self.X),self.p);v=[]
        for op,a in self.G:
            if op==0:z=D.const[a[0]]
            elif op==1:z=D.X[a[0]]
            else:
                xs=[v[i]for i in a];f=D.add if op==2 else D.mul
                while len(xs)>1:xs=[f(xs[i],xs[i+1])if i+1<len(xs)else xs[i]for i in range(0,len(xs),2)]
                z=xs[0]
            v.append(z)
        D.g(2,v[out],D.z)
        return D
    def wire_count(self):return sum(len(a)for op,a in self.G if op>=2)

# Same G3196 tight identity with depth-reduced determinant and power carriers.
def compile_depth(T,n,k,p,avec,bvec,meta=None):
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
    nv=3*n*k;N=n**3;C=Wide(2*nv+N,p);X=C.X;Y=X[nv:nv+N];Z=X[nv+N:];con=C.const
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
    def mpow(A,e):return C.matrix_power(A,e)
    def adj_det(A):return C.adj_det(A)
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
    terms=[]
    for j in range(p):
        left=mm(U,ldiag([C.power(a,j)for a in L],ZDWEV))
        term=sm(C.power(de,j),mm(left,mpow(Cnum,p-1-j)))
        terms.append(term)
    corr=[[C.sum(A[i][j] for A in terms) for j in range(n)] for i in range(n)]
    corr=ms(corr,sm(C.power(de,p-1),mm(U,ZDWEV)))
    corrected=ma(ms(H0,q0),corr)
    def minor(A):return C.det([[A[i][j]for j in J]for i in I])
    out=C.mul(con[scale],C.sub(minor(H1),minor(corrected)));D=C.lower(out)
    pkt=choose(D.G,2*nv+N,p,n);parsed=parse(pkt,2*nv+N,p,n);assert parsed
    if meta is not None:meta.update(gates=len(D.G),wide_gates=len(C.G),wide_wires=C.wire_count(),wide_depth=C.depths[out],degree=parsed[2],field=len(parsed[1])-1,minor=r,rows=I,cols=J)
    return pkt,C,out

def pack_wide(C,out,f):
    L=list(gamma(C.p))+list(gamma(len(C.G)))+list(gamma(out))
    for op,a in C.G:
        L+=gamma(op)
        if op<2:L+=gamma(a[0])
        else:
            L+=gamma(len(a))
            for v in a:L+=gamma(v)
    L+=gamma(len(f)-1);L+=encode_digits(f,C.p);L.append(1)
    return bytes(L)

def lower_wide(pkt,inputs,p,n,depth_cap):
    """Exact paid variable-fanin packet to original binary packet, no PIT oracle."""
    if not 2<=p<=n or not prime(p) or not pkt or pkt[-1]!=1 or any(b not in (0,1)for b in pkt):return None
    i=0;end=len(pkt)-1
    def nat():
        nonlocal i
        z=0
        while i<end and pkt[i]==0:i+=1;z+=1
        if i+z>=end:raise ValueError
        a=0
        for b in pkt[i:i+z+1]:a=2*a+b
        i+=z+1;return a-1
    try:
        if nat()!=p:return None
        g,out=nat(),nat()
        if not 1<=g<=end-i or out>=g:return None
        G=[];depth=[];degs=[]
        for j in range(g):
            op=nat()
            if op<2:
                a=nat()
                if a>=(p if op==0 else inputs):return None
                G.append((op,(a,)));depth.append(0);degs.append(0 if op==0 else 1)
            elif op in (2,3):
                c=nat()
                if not 2<=c<=end-i:return None
                a=tuple(nat()for _ in range(c))
                if any(v>=j for v in a):return None
                G.append((op,a));depth.append(1+max(depth[v]for v in a))
                degs.append(max(degs[v]for v in a)if op==2 else sum(degs[v]for v in a))
                if depth[-1]>depth_cap:return None
            else:return None
        m=nat()
        if m<1 or (m+1)*wd(p)!=end-i:return None
        f=decode_digits(pkt[i:end],p)
        if f is None or not irr(f,p):return None
        # Original binary grammar and exact degree guard still authoritative.
        C=Wide.__new__(Wide);C.p=p;C.X=range(inputs);C.G=G
        raw=pack(C.lower(out).G,f,p)
        return raw if parse(raw,inputs,p,n) else None
    except ValueError:return None

def wide_evalids_paid(Twire,n,Pwire,Kwire,pkt,point,depth_cap):
    z=instance_paid(Twire,n,Pwire,Kwire)
    if z is None:return False
    T,p,k=z;raw=lower_wide(pkt,6*n*k+n**3,p,n,depth_cap)
    return raw is not None and evalids_paid(Twire,n,Pwire,Kwire,raw,point)
