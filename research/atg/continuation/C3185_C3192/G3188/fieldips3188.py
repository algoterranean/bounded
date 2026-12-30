"""Literal F3 arithmetic circuit IPS packet, no GF2 parser reuse."""
from functools import lru_cache
from itertools import product

def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return tuple(a)
def pmul(a,b):
    r=[0]*(max(0,len(a)+len(b)-1))
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%3
    return trim(r)
def psub(a,b):
    return trim([((a[i]if i<len(a)else 0)-(b[i]if i<len(b)else 0))%3 for i in range(max(len(a),len(b)))])
def rem(a,b):
    a=list(trim(a));b=trim(b);assert b
    while len(a)>=len(b):
        c=a[-1]*b[-1]%3;d=len(a)-len(b)
        for j,v in enumerate(b):a[d+j]=(a[d+j]-c*v)%3
        while a and not a[-1]:a.pop()
    return tuple(a)
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return trim([(v*a[-1])%3 for v in a])if a else ()
def irr(f):
    m=len(f)-1
    if m<1 or f[-1]!=1 or any(v not in (0,1,2)for v in f):return False
    # Rabin test: gcd(f,X^{3^(m/q)}−X)=1 for each prime divisor q.
    cut=[];v=m;q=2
    while q*q<=v:
        if v%q==0:
            cut.append(m//q)
            while v%q==0:v//=q
        q+=1
    if v>1:cut.append(m//v)
    x=rem((0,1),f);u=x
    for j in range(1,m+1):
        u=rem(pmul(pmul(u,u),u),f)
        if j in cut and gcd(psub(u,x),f)!=(1,):return False
    return u==x
def digits(x,m):
    out=[]
    for _ in range(m):out.append(x%3);x//=3
    return tuple(out)
def num(a):
    x=0
    for v in reversed(a):x=3*x+v
    return x
class Field:
    def __init__(self,f):
        assert irr(f);self.f=tuple(f);self.m=len(f)-1;self.q=3**self.m
    @lru_cache(maxsize=131072)
    def add(self,a,b):
        return num(tuple((x+y)%3 for x,y in zip(digits(a,self.m),digits(b,self.m))))
    @lru_cache(maxsize=131072)
    def mul(self,a,b):
        if a==0 or b==0:return 0
        if a==1:return b
        if b==1:return a
        return num(rem(pmul(digits(a,self.m),digits(b,self.m)),self.f))
    def neg(self,a):return self.mul(2,a)

def gamma(n):
    b=bin(n+1)[2:];return (0,)*(len(b)-1)+tuple(map(int,b))
def trits(a):return bytes(b for v in a for b in (v&1,v>>1))
def untrits(w):
    if len(w)%2 or any(b not in (0,1)for b in w):return None
    a=tuple(w[i]+2*w[i+1]for i in range(0,len(w),2))
    return a if all(v<3 for v in a)else None

# Gate record: 0,1,2 constants; 3 input index; 4 addition; 5 multiplication.
def pack(G,f):
    w=list(gamma(len(G)))
    for op,a,b in G:
        w+=gamma(op)
        if op>=3:w+=gamma(a)
        if op>=4:w+=gamma(b)
    w+=gamma(len(f)-1);w+=trits(f);w.append(1)
    return bytes(w)
def parse(pkt,inputs):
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
        n=nat()
        if n<1 or n>end-j:return None
        G=[];deg=[]
        for i in range(n):
            op=nat()
            if op>5:return None
            a=nat()if op>=3 else 0;b=nat()if op>=4 else 0
            if op<=2:d=0
            elif op==3:
                if a>=inputs:return None
                d=1
            else:
                if max(a,b)>=i:return None
                d=max(deg[a],deg[b])if op==4 else deg[a]+deg[b]
            G.append((op,a,b));deg.append(d)
        m=nat()
        if m<1 or end-j!=2*(m+1):return None
        f=untrits(pkt[j:end])
        if f is None or not irr(f)or 3**m<=8*max(1,3*deg[-1]):return None
        return G,f,deg[-1]
    except (ValueError,IndexError):return None

def choose(G,inputs):
    deg=[]
    for op,a,b in G:deg.append(0 if op<3 else 1 if op==3 else max(deg[a],deg[b])if op==4 else deg[a]+deg[b])
    m=1
    while 3**m<=8*max(1,3*deg[-1]):m+=1
    f=next(digits(i,m)+(1,)for i in range(1,3**m)if i%3 and irr(digits(i,m)+(1,)))
    pkt=pack(G,f);assert parse(pkt,inputs)
    return pkt
def evalg(G,x,F):
    v=[]
    for op,a,b in G:
        v.append(op if op<3 else x[a]if op==3 else F.add(v[a],v[b])if op==4 else F.mul(v[a],v[b]))
    return v[-1]
def equations(T,n,k,x,F):
    nv=3*n*k;N=n**3;assert len(T)==N and len(x)==nv
    e=[]
    for i,j,h in product(range(n),repeat=3):
        y=T[(i*n+j)*n+h]
        for l in range(k):
            z=F.mul(F.mul(x[3*n*l+i],x[3*n*l+n+j]),x[3*n*l+2*n+h])
            y=F.add(y,F.neg(z))
        e.append(y)
    e.extend(F.add(F.mul(F.mul(a,a),a),F.neg(a))for a in x)
    return e

def evalids(T,n,k,pkt,point):
    nv=3*n*k;N=n**3
    if type(n)is not int or n<1 or len(T)!=N or any(a not in (0,1,2)for a in T)or type(k)is not int or k<0:return False
    q=parse(pkt,2*nv+N)
    if q is None:return False
    G,f,deg=q;F=Field(f);m=F.m
    if len(point)!=2*m*nv+1 or point[-1]!=1:return False
    a=untrits(point[:-1])
    if a is None:return False
    x=[num(a[i*m:(i+1)*m])for i in range(nv)]
    return evalg(G,x+[0]*(N+nv),F)==0 and evalg(G,x+equations(T,n,k,x,F),F)==1

class DAG:
    def __init__(self,n):
        self.G=[];self.memo={}
        self.z=self.g(0);self.o=self.g(1);self.two=self.g(2)
        self.X=[self.g(3,i)for i in range(n)]
    def g(self,op,a=0,b=0):self.G.append((op,a,b));return len(self.G)-1
    def gate(self,op,a,b):
        key=(op,min(a,b),max(a,b))
        if key not in self.memo:self.memo[key]=self.g(*key)
        return self.memo[key]
    def add(self,a,b):
        if a==self.z:return b
        if b==self.z:return a
        return self.gate(4,a,b)
    def mul(self,a,b):
        if a==self.z or b==self.z:return self.z
        if a==self.o:return b
        if b==self.o:return a
        return self.gate(5,a,b)
    def neg(self,a):return self.mul(self.two,a)
    def sub(self,a,b):return self.add(a,self.neg(b))
    def sum(self,L):
        a=self.z
        for v in L:a=self.add(a,v)
        return a
    def dot(self,A,B):return self.sum(self.mul(a,b)for a,b in zip(A,B))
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
        a=self.cp(M)[-1]
        return self.neg(a)if len(M)%2 else a

def instance_paid(Twire,n,Kwire):
    if type(n)is not int or n<1 or not Twire or len(Twire)!=2*n**3+1 or Twire[-1]!=1:return None
    if not Kwire or any(b!=1 for b in Kwire):return None
    T=untrits(Twire[:-1])
    return (T,len(Kwire)-1) if T is not None else None

def syntax_paid(Twire,n,Kwire,pkt):
    z=instance_paid(Twire,n,Kwire)
    return False if z is None else parse(pkt,2*3*n*z[1]+n**3)is not None

def evalids_paid(Twire,n,Kwire,pkt,point):
    z=instance_paid(Twire,n,Kwire)
    return False if z is None else evalids(z[0],n,z[1],pkt,point)
