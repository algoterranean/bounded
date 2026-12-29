from pathlib import Path
from itertools import combinations, product
from fractions import Fraction as F
from math import comb
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q
rng=random.Random(2319)

def rank(a):
    a=[list(map(F,row)) for row in a]
    r=0
    for j in range(len(a[0])):
        i=next((i for i in range(r,len(a)) if a[i][j]),None)
        if i is None:continue
        a[i],a[r]=a[r],a[i]
        t=a[r][j];a[r]=[x/t for x in a[r]]
        for i in range(r+1,len(a)):
            t=a[i][j]
            if t:a[i]=[x-t*y for x,y in zip(a[i],a[r])]
        r+=1
        if r==len(a):break
    return r

def sparse(n,k,p):
    for j in range(k+1):
        for S in combinations(range(n),j):
            for W in product(range(1,p),repeat=j):
                x=[0]*n
                for i,v in zip(S,W):x[i]=v
                yield tuple(x)

def matvec(a,x):return tuple(sum(z*v for z,v in zip(row,x)) for row in a)
def verify(a,k,p,epsilon,exhaustive=True):
    n=len(a);H=max(abs(z) for row in a for z in row);r=rank(a)
    assert epsilon<=F(1,8*p*k*(p-1))
    for i in range(n):
        assert abs((a[i][i]-F(1,p))-round(a[i][i]-F(1,p)))<=epsilon
        for j in range(i):assert abs(a[i][j]-round(a[i][j]))<=epsilon
    words=list(sparse(n,k,p));assert len(words)==sum(comb(n,j)*(p-1)**j for j in range(k+1))
    assert len(words)<=(1+F(8*p*k*(p-1),3)*H)**r
    images=[matvec(a,w) for w in words];assert len(set(images))==len(images)
    assert all(max(map(abs,v))<=k*(p-1)*H for v in images)
    ct=0
    pairs=combinations(range(len(words)),2)
    if not exhaustive:pairs=(tuple(rng.sample(range(len(words)),2)) for _ in range(4000))
    for i,j in pairs:
        m=max(z for z in range(n) if words[i][z]!=words[j][z])
        assert abs(images[i][m]-images[j][m])>=F(3,4*p)
        ct+=1
    return ct,r,len(words)

# Arbitrary upper entries, independent integral shifts and rational admissible errors.
pairs=0;cases=0
for p in (2,3,5):
  for n in (3,4,5):
    for k in (1,2):
      eps=F(1,8*p*k*(p-1))
      for _ in range(4):
        a=[[F(rng.randint(-5,5),3) if j>i else F(rng.randint(-2,2))+F(int(i==j),p)+rng.randint(-3,3)*eps/3 for j in range(n)] for i in range(n)]
        c,_,_=verify(a,k,p,eps,exhaustive=len(list(sparse(n,k,p)))<100)
        pairs+=c;cases+=1
print('sparse exact controls',cases,'digit-pair separations',pairs,flush=True)

# Real fixed-width raw chronology with literal native NO challenge and final YES.
ws=[(0,0),(0,1),(1,0)]
def unit(w):return enc(tuple(((i,b),) for i,b in enumerate(w)))
fs=list(map(unit,ws));old=[];packets=bits=0
for f,w in zip(fs,ws):
    e,ep,u=compile_portfolio(old)
    z,hit,t=run_portfolio(e,ep,u,old,f)
    assert hit is None and Q.val(f,Q.mark(w)) and not Q.qcheck(e,u,f,Q.mark(w),z,ep)
    old.append(w);packets+=1;bits+=len(z)
e,ep,u=compile_portfolio(old)
z,hit,t=run_portfolio(e,ep,u,old,fs[-1])
assert hit==ws[-1] and Q.qcheck(e,u,fs[-1],Q.mark(ws[-1]),z,ep)
packets+=1;bits+=len(z)
print('actual native unit chronology',packets,'Q packets',bits,'record bits',flush=True)

# Exact normalized unit (therefore also 3CNF) clause check scores.
# Hadamard binary code: 16 distinct words length 15; any two disagree in 8 places.
# Use dot product parity, not integer multiplication carry bits.
ws=[tuple((x&y).bit_count()%2 for y in range(1,16)) for x in range(16)]
fs=list(map(unit,ws));N=len(ws);m=len(ws[0]);t=5;k=4
A=[];checks=0
for i,f in enumerate(fs):
    row=[]
    for j,w in enumerate(ws):
        err=sum(a!=b for a,b in zip(ws[i],w))
        assert (err==0)==Q.val(f,Q.mark(w))==(i==j)
        row.append(F(1,2)*(F(m-err,m)**t));checks+=1
    A.append(row)
eps=F(1,2)*F(7,15)**t
assert eps>F(1,8*N) and eps<=F(1,16*k)
c,r,nwords=verify(A,k,2,eps,False)
print('actual coarse local clause checks',checks,'t',t,'k',k,'error',eps,'rank',r,'sparse words',nwords,'sampled pairs',c,flush=True)

# Genuine forced-unit keys with signed-correlation low-degree phase.
m=96;eps=F(1,8);ws=[]
while len(ws)<16:
    w=tuple(rng.randrange(2) for _ in range(m))
    if all(abs(sum(1 if a==b else -1 for a,b in zip(w,v)))<=2*m*eps for v in ws):ws.append(w)
fs=list(map(unit,ws));ct=0;corr=[]
for i,f in enumerate(fs):
    row=[]
    for j,w in enumerate(ws):
        assert Q.val(f,Q.mark(w))==(i==j)
        z=F(sum(1 if a==b else -1 for a,b in zip(ws[i],w)),2*m)
        assert z==F(1,2)-F(sum(a!=b for a,b in zip(ws[i],w)),m)
        assert z==F(1,2) if i==j else abs(z)<=eps
        row.append(z);ct+=1
    corr.append(row)
assert rank(corr)<=m
print('actual signed-score unit controls',ct,'m',m,'N',len(ws),'max offdiag',max(abs(corr[i][j]) for i in range(len(ws)) for j in range(i)),flush=True)
