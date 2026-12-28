from itertools import product
from random import Random

def bits(q): return list(product((0,1),repeat=q))
def mask(labels,truth):
    return tuple(int(any(t and a[j] for a,t in zip(labels,truth))) for j in range(len(labels[0])))
def raw(f):
    z=[]
    for cl in f:
        z += [0,0,0]
        for j,p in cl:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def sat(f):
    n=max((j+1 for cl in f for j,_ in cl),default=0)
    return any(all(any(w[j]==p for j,p in c) for c in f) for w in bits(n))
def disjoin(fs):
    if not fs:return [[]]
    off=len(fs)
    clauses=[[(i,1) for i in range(len(fs))]]
    for i,f in enumerate(fs):
        n=max((j+1 for cl in f for j,_ in cl),default=0)
        clauses += [[(i,0)]+[(off+j,p) for j,p in cl] for cl in f]
        off+=n
    return clauses

checks=sat_removed=0
for k in range(1,5):
    allm=bits(k);labels=allm[1:];L=len(labels)
    # Additional outside-list bit allows positive outside selected subset.
    for tt in bits(L+1):
        c=mask(labels,tt[:-1])
        for b in allm:
            if c==b:continue
            if not any(b):assert any(tt[:-1])
            else:
                i=labels.index(b)
                assert any(tt)==any(tt[:i]+tt[i+1:])
                sat_removed+=tt[i]
            checks+=1

rng=Random(1558)
fixtures=[[],[[]],[[(0,1)]],[[(0,0),(0,1)]],[[(0,0)],[(0,1)]]]
raw_checks=0
for k in (1,2,3):
    labels=bits(k)[1:]
    for trial in range(80):
        fs=[rng.choice(fixtures) for a in labels]
        # use up to four simple unit/empty blocks per raw query at k<=3
        c=mask(labels,[sat(f) for f in fs])
        queries=[disjoin([f for a,f in zip(labels,fs) if a[j]]) for j in range(k)]
        for x,b in zip(queries,c):
            assert raw(x)[-1]==1
            assert sat(x)==bool(b)
            raw_checks+=1

# Simulate the complete pruning algorithm with actual tiny residual CNFs;
# adversarial comparator chooses arbitrary wrong masks.
def decide(F,n,k):
    labels=bits(k)[1:];L=len(labels);lis=[F]
    for v in range(n+1):
        while len(lis)>=L:
            c=mask(labels,[sat(f) for f in lis[:L]])
            b=rng.choice([x for x in bits(k) if x!=c])
            if not any(b):return True
            lis.pop(labels.index(b))
        if not lis:return False
        if v<n:lis=[f+[[(v,bit)]] for f in lis for bit in (0,1)]
    return any(sat(f) for f in lis)
alg_checks=0
for n in range(1,5):
    for _ in range(120):
        F=[[(rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(4))] for _ in range(rng.randrange(7))]
        for k in range(1,4):
            assert decide(F,n,k)==sat(F)
            alg_checks+=1
print('exclusion/prune cases',checks,'SAT entry removals',sat_removed,'raw disjunction controls',raw_checks,'complete adversarial runs',alg_checks)
