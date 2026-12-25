"""Finite control for R271 class-CNF and counting. Not a native simulation."""
from itertools import product
from random import Random
rng=Random(271)
checks=cases=count_checks=0
# Literal (name, neg, edit_class or -1). Edits occur only on negative signs.
def sat(F,a):
    return all(any(bool(a[i]) ^ bool(neg) for i,neg,_ in c) for c in F)
for _ in range(22000):
    m=rng.randint(1,4); k=rng.randint(1,4)
    F=[]
    for c in range(rng.randint(1,5)):
        clause=[]
        for _ in range(rng.randint(1,4)):
            i=rng.randrange(m); neg=rng.randrange(2)
            j=rng.randrange(k) if neg and rng.randrange(3) else -1
            clause.append((i,neg,j))
        F.append(clause)
    def variant(z):
        return [[(i,neg if j<0 else z[j],j) for i,neg,j in c] for c in F]
    G=variant([0]*k)
    a=rng.choice(list(product(range(2),repeat=m)))
    b=rng.choice(list(product(range(2),repeat=m)))
    if not sat(F,a) or not sat(G,b) or sat(F,b):continue
    cases+=1
    nonfree={j for j in range(k) if rng.randrange(4)==0}
    A=[]
    for c in F:
        if any(j<0 and (bool(a[i]) ^ bool(neg)) for i,neg,j in c):continue
        A.append([(j,1-a[i]) for i,neg,j in c if j>=0])
    B=[]
    for idx,c in enumerate(F):
        if any(j<0 and (bool(b[i]) ^ bool(neg)) for i,neg,j in c):continue
        B.append((idx,[(j,b[i]) for i,neg,j in c if j>=0]))
    for z in product(range(2),repeat=k):
        if any(z[j] for j in nonfree):continue
        W=variant(z)
        accept=any(not z[j0] and all(any(z[j]==v for j,v in c) for c in A)
                   and all(z[j]==v for j,v in units)
                   for j0 in range(k) for _,units in B)
        actual=not all(z) and sat(W,a) and not sat(W,b)
        assert accept==actual,(F,a,b,z,A,B)
        checks+=1
    if nonfree or set(j for c in F for _,_,j in c if j>=0)!=set(range(k)):continue
    blocked=set()
    for c in F:
        ts=[j for i,neg,j in c if bool(a[i])^bool(neg)]
        if len(set(ts))==1 and ts[0]>=0:blocked.add(ts[0])
    Cstar=next(c for c in F if not sat([c],b))
    bad_b=set(j for _,_,j in Cstar if j>=0)
    if k>len(blocked)+len(bad_b):
        assert any(sat(variant([int(h!=j) for h in range(k)]),a)
                   and not sat(variant([int(h!=j) for h in range(k)]),b)
                   for j in range(k))
        count_checks+=1
print('R271',cases,checks,count_checks)
