"""Separate generic prime-valued full IPS packet, p<=paid dense side n.
Fixed-width p-digits; gamma records; exact monic irreducible guard."""
from functools import lru_cache
from itertools import product

# Avoid floating point for large numeric input; p<=n checked before primality.
from math import isqrt
def prime(p):return type(p)is int and (p==2 or (p>=3 and p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2))))
def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return tuple(a)
def pmul(a,b,p):
    r=[0]*max(0,len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%p
    return trim(r)
def psub(a,b,p):return trim([((a[i]if i<len(a)else 0)-(b[i]if i<len(b)else 0))%p for i in range(max(len(a),len(b)))])
def rem(a,b,p):
    a=list(trim(a));b=trim(b);assert b
    inv=pow(b[-1],p-2,p)
    while len(a)>=len(b):
        z=a[-1]*inv%p;d=len(a)-len(b)
        for j,v in enumerate(b):a[d+j]=(a[d+j]-z*v)%p
        while a and not a[-1]:a.pop()
    return tuple(a)
def gcd(a,b,p):
    while b:a,b=b,rem(a,b,p)
    return trim([v*pow(a[-1],p-2,p)%p for v in a])if a else ()
def ppow(a,e,f,p):
    z=(1,)
    while e:
        if e&1:z=rem(pmul(z,a,p),f,p)
        e//=2
        if e:a=rem(pmul(a,a,p),f,p)
    return z
def irr(f,p):
    m=len(f)-1
    if m<1 or f[-1]!=1 or any(not 0<=v<p for v in f):return False
    cuts=[];v=m;q=2
    while q*q<=v:
        if v%q==0:
            cuts.append(m//q)
            while v%q==0:v//=q
        q+=1
    if v>1:cuts.append(m//v)
    x=rem((0,1),f,p);u=x
    for j in range(1,m+1):
        u=ppow(u,p,f,p)
        if j in cuts and gcd(psub(u,x,p),f,p)!=(1,):return False
    return u==x
def digits(x,m,p):
    a=[]
    for _ in range(m):a.append(x%p);x//=p
    return tuple(a)
def number(a,p):
    x=0
    for v in reversed(a):x=p*x+v
    return x
class Field:
    def __init__(self,p,f):
        assert prime(p) and irr(f,p);self.p=p;self.f=tuple(f);self.m=len(f)-1;self.q=p**self.m
    @lru_cache(maxsize=131072)
    def add(self,a,b):
        return number(tuple((x+y)%self.p for x,y in zip(digits(a,self.m,self.p),digits(b,self.m,self.p))),self.p)
    @lru_cache(maxsize=131072)
    def mul(self,a,b):
        if not a or not b:return 0
        if a==1:return b
        if b==1:return a
        return number(rem(pmul(digits(a,self.m,self.p),digits(b,self.m,self.p),self.p),self.f,self.p),self.p)
    def neg(self,a):return self.mul(self.p-1,a)
    def power(self,a,e):
        z=1
        while e:
            if e&1:z=self.mul(z,a)
            e//=2
            if e:a=self.mul(a,a)
        return z
def wd(p):return (p-1).bit_length()
def encode_digits(a,p):
    w=wd(p);return bytes((v>>i)&1 for v in a for i in range(w))
def decode_digits(w,p):
    d=wd(p)
    if len(w)%d or any(b not in (0,1)for b in w):return None
    a=tuple(sum(w[i+j]<<j for j in range(d))for i in range(0,len(w),d))
    return a if all(v<p for v in a)else None
def gamma(n):
    b=bin(n+1)[2:];return (0,)*(len(b)-1)+tuple(map(int,b))
# op 0 const digit, op1 input, op2 add, op3 mul.
def pack(G,f,p):
    w=list(gamma(p))+list(gamma(len(G)))
    for op,a,b in G:
        w+=gamma(op);w+=gamma(a)
        if op>=2:w+=gamma(b)
    w+=gamma(len(f)-1);w+=encode_digits(f,p);w.append(1)
    return bytes(w)
def parse(pkt,inputs,p,n):
    # Explicit physical n from checked instance; do not trial-divide huge
    # claimed p on a small input.
    if not 2<=p<=n or not prime(p):return None
    if not pkt or pkt[-1]!=1 or any(b not in (0,1)for b in pkt):return None
    j=0;end=len(pkt)-1
    def nat():
        nonlocal j
        z=0
        while j<end and pkt[j]==0:j+=1;z+=1
        if j+z>=end:raise ValueError
        a=0
        for b in pkt[j:j+z+1]:a=2*a+b
        j+=z+1;return a-1
    try:
        if nat()!=p:return None
        g=nat()
        if g<1 or g>end-j:return None
        G=[];deg=[]
        for i in range(g):
            op=nat();a=nat();b=nat()if op>=2 else 0
            if op==0:
                if a>=p:return None
                d=0
            elif op==1:
                if a>=inputs:return None
                d=1
            elif op in (2,3):
                if max(a,b)>=i:return None
                d=max(deg[a],deg[b])if op==2 else deg[a]+deg[b]
            else:return None
            G.append((op,a,b));deg.append(d)
        m=nat()
        if m<1 or end-j!=wd(p)*(m+1):return None
        f=decode_digits(pkt[j:end],p)
        if f is None or not irr(f,p)or p**m<=8*max(1,max(3,p)*deg[-1]):return None
        return G,f,deg[-1]
    except (ValueError,IndexError):return None
def choose(G,inputs,p,n):
    deg=[]
    for op,a,b in G:deg.append(0 if op==0 else 1 if op==1 else max(deg[a],deg[b])if op==2 else deg[a]+deg[b])
    m=1
    while p**m<=8*max(1,max(3,p)*deg[-1]):m+=1
    f=next(digits(i,m,p)+(1,)for i in range(1,p**m)if i%p and irr(digits(i,m,p)+(1,),p))
    pkt=pack(G,f,p);assert parse(pkt,inputs,p,n)
    return pkt
def evalg(G,x,F):
    v=[]
    for op,a,b in G:v.append(a if op==0 else x[a]if op==1 else F.add(v[a],v[b])if op==2 else F.mul(v[a],v[b]))
    return v[-1]
def equations(T,n,k,x,F):
    nv=3*n*k;assert len(T)==n**3 and len(x)==nv
    e=[]
    for i,j,h in product(range(n),repeat=3):
        y=T[(i*n+j)*n+h]
        for l in range(k):y=F.add(y,F.neg(F.mul(F.mul(x[3*n*l+i],x[3*n*l+n+j]),x[3*n*l+2*n+h])))
        e.append(y)
    e.extend(F.add(F.power(a,F.p),F.neg(a))for a in x)
    return e
def instance_paid(Twire,n,Pwire,Kwire):
    if type(n)is not int or n<1 or not Pwire or len(Pwire)>n+1 or any(v!=1 for v in Pwire):return None
    p=len(Pwire)-1
    if not prime(p) or not Kwire or any(v!=1 for v in Kwire):return None
    if not Twire or len(Twire)!=wd(p)*n**3+1 or Twire[-1]!=1:return None
    T=decode_digits(Twire[:-1],p)
    return (T,p,len(Kwire)-1)if T is not None else None
def syntax_paid(Twire,n,Pwire,Kwire,pkt):
    z=instance_paid(Twire,n,Pwire,Kwire)
    return False if z is None else parse(pkt,6*n*z[2]+n**3,z[1],n)is not None
def evalids_paid(Twire,n,Pwire,Kwire,pkt,point):
    z=instance_paid(Twire,n,Pwire,Kwire)
    if z is None:return False
    T,p,k=z;nv=3*n*k;N=n**3;q=parse(pkt,2*nv+N,p,n)
    if q is None:return False
    G,f,_=q;F=Field(p,f);m=F.m
    if len(point)!=wd(p)*m*nv+1 or point[-1]!=1:return False
    a=decode_digits(point[:-1],p)
    if a is None:return False
    x=[number(a[i*m:(i+1)*m],p)for i in range(nv)]
    return evalg(G,x+[0]*(N+nv),F)==0 and evalg(G,x+equations(T,n,k,x,F),F)==1
class DAG:
    def __init__(self,n,p):
        self.p=p;self.G=[];self.memo={}
        self.const=[self.g(0,a)for a in range(p)];self.z=self.const[0];self.o=self.const[1]
        self.X=[self.g(1,j)for j in range(n)]
    def g(self,op,a,b=0):self.G.append((op,a,b));return len(self.G)-1
    def gate(self,op,a,b):
        key=(op,min(a,b),max(a,b))
        if key not in self.memo:self.memo[key]=self.g(*key)
        return self.memo[key]
    def add(self,a,b):
        if a==self.z:return b
        if b==self.z:return a
        return self.gate(2,a,b)
    def mul(self,a,b):
        if a==self.z or b==self.z:return self.z
        if a==self.o:return b
        if b==self.o:return a
        return self.gate(3,a,b)
    def neg(self,a):return self.mul(self.const[-1],a)
    def sub(self,a,b):return self.add(a,self.neg(b))
    def sum(self,L):
        a=self.z
        for b in L:a=self.add(a,b)
        return a
    def dot(self,A,B):return self.sum(self.mul(a,b)for a,b in zip(A,B))
    def power(self,a,e):
        z=self.o
        while e:
            if e&1:z=self.mul(z,a)
            e//=2
            if e:a=self.mul(a,a)
        return z
    def cp(self,M):
        n=len(M)
        if not n:return [self.o]
        a=M[0][0];R=M[0][1:];v=[row[0]for row in M[1:]];B=[row[1:]for row in M[1:]]
        q=[self.o,self.neg(a)]
        for j in range(n-1):
            q.append(self.neg(self.dot(R,v)))
            if j<n-2:v=[self.dot(row,v)for row in B]
        c=self.cp(B)
        return [self.sum(self.mul(q[i-j],c[j])for j in range(min(i+1,n)))for i in range(n+1)]
    def det(self,M):
        a=self.cp(M)[-1];return self.neg(a)if len(M)%2 else a
