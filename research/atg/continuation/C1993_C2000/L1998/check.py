from itertools import product
from random import Random
rng=Random(1998)
# Actual tiny CNF certificates: positive assignments or exhaustive negative
# table with a checked failing clause for every assignment.
def val(F,bs): return all(any(bs[abs(l)-1]==(l>0) for l in c) for c in F)
def gen(n,i):
    m=3
    return [tuple((1+(n+j+i)%m)*(-1 if ((n+i+j+q)&1) else 1)
                  for q in range(1)) for j in range(1+(n+i)%4)]
def cert(F):
    neg=[]
    for bs in product((0,1),repeat=3):
        if val(F,bs):return ('+',bs)
        bad=next(j for j,c in enumerate(F) if not any(bs[abs(l)-1]==(l>0) for l in c))
        neg.append((bs,bad))
    return ('-',neg)
def check(F,Z):
    if Z[0]=='+':return val(F,Z[1])
    return len(Z[1])==8 and all(not any(bs[abs(l)-1]==(l>0) for l in F[j]) for bs,j in Z[1])
mask=set(range(1,101)); checks=0
for i in range(1,5):
    old=mask.copy()
    mask={n for n in mask if n%(i+1)!=0 and check(gen(n,i),cert(gen(n,i)))}
    assert mask<=old and mask
    for n in mask:
        for j in range(1,i+1):
            assert check(gen(n,j),cert(gen(n,j)));checks+=1
# Black-box deterministic term transcripts; oracle row programming must not
# change any queried answer. Tiny scales are diagnostics, not asymptotics.
programmed=queries=0
for n in range(6,10):
    ell=16; B=32; O={}; touched=set(); transcript=[]
    for k in range(1,5):
        y=0
        local=[]
        for j in range(k*7):
            x=(y*13+j*17+k)%(1<<n); bit=(j+k)%ell
            a=(x,bit); touched.add(x)
            v=O.setdefault(a,0)
            local.append((a,v)); y=((y<<1)^v^j^k)%(1<<ell)
        transcript.extend(local);queries+=len(local)
        x=next(x for x in range(min(1<<n,B**2)) if x not in touched)
        touched.add(x)
        for i in range(ell): O[x,i]=(y>>i)&1
        assert all(O[a]==v for a,v in transcript)
        assert sum(O[x,i]<<i for i in range(ell))==y
        programmed+=1
print(f'{checks} nested actual signed CNF checks; {programmed} fresh programmed root rows; {queries} preserved deterministic query replies')
