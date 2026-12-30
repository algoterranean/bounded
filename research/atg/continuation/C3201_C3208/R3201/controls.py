"""Same-n hash and stateless tree correctness with INSECURE toy OWP."""
from itertools import product
from pathlib import Path
from random import Random
rng=Random(3201)
def bits(x,n):return tuple((x>>i)&1 for i in reversed(range(n)))
def num(x):return sum(v<<i for i,v in enumerate(reversed(x)))
def enc(w):return tuple(t for b in w for t in (0,b))+(1,)
def f(x,n):return (3*x+1)%(1<<n)
def H(x,v,n):
    z=f(x,n);j=v.bit_length()-1
    z=z^v if z>>j&1 else z
    return (z&((1<<j)-1))|((z>>(j+1))<<j)
def base_hash(w,keys,n):
    x=num(w[:n-1])
    for bit,v in zip(w[n-1:],keys):x=H(2*x+bit,v,n)
    return bits(x,n-1)
def hash_long(w,keys,n):
    for K in keys:
        w=tuple(b for j in range(0,len(w),2*(n-1)) for b in base_hash(w[j:j+2*(n-1)],K,n))
    assert len(w)==n-1
    return w
def prg(seed,n):
    x=seed>>n;r=seed% (1<<n);h=0
    for _ in range(2*n):h=(h<<1)|((x&r).bit_count()%2);x=f(x,n)
    return (((x<<n)|r)<<(2*n))|h
def prf(seed,address,n):
    for b in address:
        y=prg(seed,n);seed=(y&((1<<(2*n))-1)) if b else y>>(2*n)
    return seed%(1<<n)
class Scheme:
    def __init__(self,n,seed):
        self.n=n;self.seed=seed;self.t=1
        while (n-1)*2**self.t < 1+2*(n-1)*n*(2+self.t):self.t+=1
        self.L=(n-1)*2**self.t;self.words=(n-1)*(2+self.t);self.pk=self.node(())[0]
    def node(self,path):
        n=self.n;w=[prf(self.seed,enc(path)+enc(tuple(map(int,bin(i)[2:]))),n) for i in range(self.words)]
        a=2*(n-1);pk=tuple(f(s,n) for s in w[:a])+tuple(x or 1 for x in w[a:])
        return pk,tuple(w[:a])
    def digest(self,pk,ch):
        n=self.n;a=2*(n-1)
        K=[pk[a+i*(n-1):a+(i+1)*(n-1)] for i in range(self.t)]
        raw=(0,) if ch is None else (1,)+tuple(b for p in ch for x in p for b in bits(x,n))
        assert len(raw)<=self.L
        return hash_long(raw+(0,)*(self.L-len(raw)),K,n)
    def signlocal(self,path,ch):
        pk,w=self.node(path);return tuple(w[2*i+b] for i,b in enumerate(self.digest(pk,ch)))
    def checklocal(self,pk,ch,tag):
        if len(pk)!=self.words or len(tag)!=self.n-1:return False
        return all(f(x,self.n)==pk[2*i+b] for i,(x,b) in enumerate(zip(tag,self.digest(pk,ch))))
    def sign(self,msg):
        path=();out=[]
        for b in enc(msg):
            ch=(self.node(path+(0,))[0],self.node(path+(1,))[0])
            out.append((ch,self.signlocal(path,ch)));path+=(b,)
        return tuple(out),self.signlocal(path,None)
    def verify(self,msg,sig):
        path=enc(msg);nodes,tag=sig
        if len(nodes)!=len(path):return False
        pk=self.pk
        for b,(ch,s) in zip(path,nodes):
            if not self.checklocal(pk,ch,s):return False
            pk=ch[b]
        return self.checklocal(pk,None,tag)
ct=0
for n in range(2,7):
 for x,y in product(range(1<<n),repeat=2):
    if f(x,n)==y:continue
    v=f(x,n)^y
    pre=next(z for z in range(1<<n) if f(z,n)==y)
    assert H(x,v,n)==H(pre,v,n) and x!=pre
    assert all(z in (x,pre) for z in range(1<<n) if H(z,v,n)==H(x,v,n))
    ct+=1
print('same-n quotient complete target-collision controls',ct)
sigs=0
for n in (2,3,4):
 S=Scheme(n,rng.randrange(1<<(2*n)))
 for msg in [(),(0,),(1,),(0,1),(1,0)]:
    t=S.sign(msg);assert S.verify(msg,t) and t==S.sign(msg);sigs+=1
    assert not S.verify(msg+(0,),t)
 print('toy stateless tree n',n,'node words',S.words,'hash input bits',S.L)
print('genuine toy deterministic tree packets',sigs,'repeat exact and wrong-length rejects',sigs)
