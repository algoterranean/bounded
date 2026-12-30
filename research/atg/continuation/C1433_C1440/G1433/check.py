"""Actual raw/native two-round multiplicity control and finite adelic/tensor-power identities."""
import math,sys
from pathlib import Path
from itertools import product,combinations
from random import Random
sys.dont_write_bytecode=True
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C1201'))
from native_wrapper1130 import Row,Machine,serialize,parse,scan_index

def raw(f):
    z=[]
    for c in f:
        z += [0,0,0]
        for j,p in c:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def parse_raw(z):
    i=0;f=[]
    while z[i:]!=(1,):
        assert z[i:i+3]==(0,0,0);i+=3;c=[]
        while z[i:i+3]!=(0,0,1):
            assert z[i:i+2]==(0,1);p=not z[i+2];i+=3;j=0
            while z[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and z[i:i+3]==(1,0,1);i+=3;c.append((j-1,p))
        i+=3;f.append(c)
    return f

def val(F,a):
    f=parse_raw(F);n=max((j+1 for c in f for j,p in c),default=0)
    return bool(a) and a[-1]==1 and len(a)==n+1 and all(any(bool(a[j])==p for j,p in c) for c in f)
def choice(ps):
    f=[[(0,True),(0,False)]];off=1;counts=[]
    for b,plist in enumerate(ps):
        counts.append(math.prod(plist))
        for p in plist:
            inds=list(range(off,off+p));off+=p
            for c in [[(j,True) for j in inds]]+[[(i,False),(j,False)] for i,j in combinations(inds,2)]:f.append([(0,not bool(b))]+c)
            for j in inds:f.append([(0,bool(b)),(j,False)])
    return raw(f),off,counts
q=2
def rule(i,a,w):
    if i==0:return Row(1,tuple(w)+(2,1,1,1,1,1))
    return Row(q if a==1 else q+1,tuple(w)+(1,1,1,1,1,1))
rows=tuple(rule(i,a,w) for i in range(q) for a in range(4) for w in product(range(3),repeat=5))
e=serialize(rows,q,5);assert parse(e,5)==(q,rows)
def verdict(F):
    M=Machine(F,5,q,lambda i,a,w:rows[scan_index(i,a,w)])
    s=M.run(10);assert M.t==2 and s in (q,q+1);return s==q
B0=raw([[(0,True)],[(0,False)]]);B1=raw([])
assert verdict(B0) and not verdict(B1) and not val(B0,()) and val(B1,(1,))
assert not val(B0,(0,1)) and not val(B0,(1,1))
rawchecks=0;validprefixes=0;fixtures=0
for ps in [([],[]),([2],[3]),([2,2],[3]),([2],[3,3]),([2,3],[2]),([3],[5]),([2,2,2],[2,3])]:
    F,n,expected=choice(ps);assert verdict(F)
    got=[0,0]
    for x in product((0,1),repeat=n):
        rawchecks+=1
        if val(F,x+(1,)):
            got[x[0]]+=1;validprefixes+=1
            target,w=(B0,()) if x[0]==0 else (B1,(1,))
            assert val(target,w)==bool(x[0]) and verdict(target)!=bool(x[0])
    assert got==expected;fixtures+=1
print(f'actual marked assignment controls={rawchecks}; genuine prefix multiplicity controls={validprefixes}; actual physical source fixtures={fixtures}; serialized native rows={len(rows)}')

def vp(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

def H(keys,d,w):
    if not keys:return -math.inf
    K={}
    for b,n in keys:K[b]=K.get(b,0)+1
    return w*math.log(sum(k**(d/w) for k in K.values()))
def qlaw(keys,d,w):
    K={}
    for b,n in keys:K[b]=K.get(b,0)+1
    Z=sum(k**(d/w) for k in K.values())
    return [K[b]**(d/w-1)/Z for b,n in keys]
def local(keys,d,w,lam,p=None):
    ds=d if p else d+lam/2;ws=w if p else w+lam/2
    S={}
    for b,n in keys:S[b]=S.get(b,0)+((p**(-lam*vp(n,p)/ds)) if p else n**(lam/ds))
    return ws*math.log(sum(s**(ds/ws) for s in S.values()))
def close(a,b):return abs(a-b)<1e-8
R=Random(1433);adelic=0;powers=0;truncations=0;congruences=0
for _ in range(30):
    keys=[(R.randrange(2),2**R.randrange(4)*3**R.randrange(3)*5**R.randrange(2)) for i in range(R.randrange(2,6))]
    d=1;w=1.5;lam=.7;h=H(keys,d,w);qstar=qlaw(keys,d,w);assert close(sum(qstar),1)
    ent=-sum(q*math.log(q) for q in qstar);mu=sum(q*math.log(n) for q,(b,n) in zip(qstar,keys));pvals=[local(keys,d,w,lam,p) for p in (2,3,5)];arch=local(keys,d,w,lam)
    assert sum(v-h for v in pvals)+arch-h>=lam*ent/2-1e-8
    assert sum(h-v for v in pvals)<=lam*mu+1e-8
    assert mu<=math.log(sum(n for b,n in keys))-ent+1e-8;adelic+=1
    for m in (2,3):
        Kpow=[(tuple(keys[i][0] for i in seq),math.prod(keys[i][1] for i in seq)) for seq in product(range(len(keys)),repeat=m)]
        assert close(H(Kpow,d,w),m*h)
        for p,pv in zip((2,3,5),pvals):assert close(local(Kpow,d,w,lam,p),m*pv)
        assert close(local(Kpow,d,w,lam),m*arch);powers+=1
        for p in (2,3,5):
            mean=sum(q*vp(n,p) for q,(b,n) in zip(qstar,keys))
            if mean<=0:continue
            eps=mean/4;Bm=math.floor(m*(mean-eps));ret=[];prob=0.0
            for seq in product(range(len(keys)),repeat=m):
                b=tuple(keys[i][0] for i in seq);n=math.prod(keys[i][1] for i in seq)
                if vp(n,p)<Bm:ret.append((b,n));prob+=math.prod(qstar[i] for i in seq)
                else:assert n%(p**Bm)==0;congruences+=1
            yy=H(ret,d,w);rval=0 if not ret else math.exp((yy-m*h)/w)
            assert rval<=prob**(d/w)+1e-8
            vmax=max(vp(n,p) for b,n in keys)
            assert rval<=math.exp(-2*(d/w)*m*eps**2/vmax**2)+1e-8;truncations+=1
print(f'full local-global budget controls={adelic}; exact tensor-power additivity controls={powers}; prime truncation entropy controls={truncations}; genuine congruence checks={congruences}')
