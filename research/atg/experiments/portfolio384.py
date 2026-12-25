"""D384 finite semantic controls: actual raw grammar, conditioned kernel, local chart masks."""
from pathlib import Path
from itertools import product
from random import Random
from math import log2
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
from gate375 import block,parse as graphparse,solve as graphsolve

def kernel(F,p,h):
    C,m=parse(F);ell=len(p)
    if ell>m:return None,False
    E=[]
    for c in C:
        if any(abs(j)<=ell and (p[abs(j)-1]=='1')==(j>0) for j in c):continue
        c=[j for j in c if abs(j)>ell]
        neg=list(dict.fromkeys(j for j in c if j<0))
        if len(neg)>h:continue
        pos=list(dict.fromkeys(j for j in c if j>0))[:h]
        E.append(neg+pos)
    if len(E)>h:return None,False
    names=sorted({abs(j) for c in E for j in c})
    for bits in product((0,1),repeat=len(names)):
        if sum(bits)>h:continue
        D=dict(zip(names,bits))
        if all(any(bool(D[abs(j)])==(j>0) for j in c) for c in E):
            a=p+''.join(str(D.get(j,0)) for j in range(ell+1,m+1))
            assert V(F,a) and a.startswith(p) and a[ell:].count('1')<=h
            return a,True
    return None,True

def oracle(F,p):
    C,m=parse(F);ell=len(p)
    if ell>m:return False
    names=sorted({abs(j) for c in C for j in c if abs(j)>ell})
    for bits in product((0,1),repeat=len(names)):
        D=dict(zip(names,bits))
        if all(any((p[abs(j)-1]=='1' if abs(j)<=ell else bool(D[abs(j)]))==(j>0) for j in c) for c in C):return True
    return False

def local(F,p,K,w):
    acquired=graphparse(F,K)
    if acquired is None:return None
    gates,suffix=acquired;seeds=list(product((0,1),repeat=K));N=1<<K
    values={j:sum(t[j-1]<<i for i,t in enumerate(seeds)) for j in range(1,K+1)}
    allmask=(1<<N)-1;mask=allmask;M=K+len(gates)
    if len(p)>M:return False
    def compatible(j,v):
        return v if p[j-1]=='1' else allmask^v
    for j,v in values.items():
        if j<=len(p):mask&=compatible(j,v)
    for op,u,v,z in gates:
        if u not in values or v not in values:return None
        zvec=values[u]&values[v] if op=='and' else values[u]^values[v]
        values[z]=zvec
        if z<=len(p):mask&=compatible(z,zvec)
        if z-w>K:del values[z-w]
    for c in suffix:
        cm=0
        for j in c:
            if abs(j) not in values:return None
            cm|=values[abs(j)] if j>0 else allmask^values[-j]
        mask&=cm
    return bool(mask)

rng=Random(384);exact=overflow=patched=gate_checks=gate_overflow=0
assert kernel(cnf([[1],[2],[3],[-40,-41]]),'11',1)[0] is not None
assert kernel(cnf([[-1,-2]]),'11',1)==(None,True)
for _ in range(500):
    ns=rng.sample(range(1,60),rng.randrange(1,8))+[1,2,3]
    F=cnf([[rng.choice((-1,1))*rng.choice(ns) for _ in range(rng.randrange(7))] for _ in range(rng.randrange(8))])
    p=''.join(rng.choice('01') for _ in range(rng.randrange(5)))
    for h in (1,2,3):
        a,source=kernel(F,p,h)
        if source:
            assert (a is not None)==oracle(F,p);exact+=1
            if a is not None:patched+=1
        else:overflow+=1

for _ in range(275):
    K=rng.randrange(1,4);M=rng.randrange(K,K+7);w=rng.randrange(1,4)
    clauses=[(i,-i) for i in range(1,K+1)]
    local_only=rng.randrange(4)!=0
    for z in range(K+1,M+1):
        choices=list(range(1,K+1))+list(range(max(K+1,z-w),z)) if local_only else list(range(1,z))
        clauses+=block(rng.choice(('and','xor')),rng.choice(choices),rng.choice(choices),z)
    clauses.append((-1,1))
    choices=list(range(1,K+1))+list(range(max(K+1,M-w+1),M+1)) if local_only else list(range(1,M+1))
    for _ in range(rng.randrange(5)):
        clauses.append(tuple(rng.choice((-1,1))*rng.choice(choices) for _ in range(rng.randrange(4))))
    raw=cnf(clauses)
    for ell in (0,rng.randrange(1,M+2)):
        p=''.join(rng.choice('01') for _ in range(ell))
        actual=any(''.join(map(str,a)).startswith(p) and V(raw,''.join(map(str,a))) for a in graphsolve(clauses,K))
        out=local(clauses,p,K,w)
        if out is None:
            assert not local_only;gate_overflow+=1
        else:
            assert out==actual;gate_checks+=1
for P,coeffs in product((1,80,10000),((10,30),(2,5,180))):
    C=sum(coeffs)+10;T=(4*(C+2*P+8)+16)**2
    for n in (T,2*T,10*T):
        x=n+2
        assert (2*P+8)*x+C*x*(1+log2(x))<=x*x
print('conditioned kernel exact',exact,'kernel positive',patched,'overflow',overflow,'local chart exact',gate_checks,'local overflow',gate_overflow)
