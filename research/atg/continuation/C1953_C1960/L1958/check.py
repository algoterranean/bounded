from itertools import product
from random import Random

# Tiny explicit inversion controls, not crypto. Each raw CNF is an actual
# truth-table compilation for a finite diagnostic f; no complexity claim.
def f(m,x): return (x*x+3*x)%(1<<m)
def raw(m,y,p):
    F=[]
    for bs in product((0,1),repeat=m):
        x=sum(b<<i for i,b in enumerate(bs))
        if f(m,x)!=y or tuple(bs[:len(p)])!=tuple(p):
            F.append(tuple(i+1 if b==0 else -(i+1) for i,b in enumerate(bs)))
    return F
def sat(F,m):
    return any(all(any(bs[abs(l)-1]==(l>0) for l in c) for c in F)
               for bs in product((0,1),repeat=m))
cnt=queries=audits=0
for m in range(1,7):
    for y in sorted({f(m,x) for x in range(1<<m)}):
        p=[]
        assert sat(raw(m,y,p),m); audits+=1
        for _ in range(m):
            p.append(0 if sat(raw(m,y,p+[0]),m) else 1); queries+=1
            assert sat(raw(m,y,p),m); audits+=1
        assert f(m,sum(b<<i for i,b in enumerate(p)))==y
        cnt+=1
clips=0
for elapsed,horizon,collect in product(range(11),repeat=3):
    if elapsed<=horizon and elapsed<=collect:
        assert elapsed<=min(horizon,collect); clips+=1
# Deliberately conservative polynomial model of unroller overhead,
# compare exact integer bitlength with s^3; no giant fuel word built.
sizes=0
for k,q,h in product(range(2,5),range(1,5),range(1,4)):
    for s in range(100,105):
        m=s**(3*k); d=s//2; e=s-d
        T=(m**q+2)**d
        C=20*(1+e+d+m+T)**h
        assert C.bit_length()<=s**3
        sizes+=1
print(f'{cnt} tiny image inversions; {queries} selected raw prefix queries; {audits} exact prefix audit checks; {clips} clipped-fuel cases; {sizes} exact numeric scale comparisons')
