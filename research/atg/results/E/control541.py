"""Synthetic control: path support vs union, weighted acyclic bound.
Not a native W instance, PV proof, or actual ground-stage solve."""
from random import Random
rng=Random(541)
for k in range(1,9):
    terms=list(range(1<<k))
    union=set(terms)
    for tag in terms:
        prefix=0; tests=0
        for shift in range(k-1,-1,-1):
            prefix=(prefix<<1)|((tag>>shift)&1); tests+=1
        leaf=[prefix]
        checks=0
        found=None
        for i in leaf:
            checks+=1
            if i==tag:found=i;break
        assert found==tag and tests==k and checks==1
    assert len(union)==1<<k
dags=paths=0
for _ in range(250):
    n=rng.randrange(2,12)
    w=[rng.randrange(1,20) for _ in range(n)]
    edges=[[(j,rng.randrange(0,20)) for j in range(i+1,n) if rng.random()<.4]
           for i in range(n)]
    best=[0]*n
    for i in range(n-1,-1,-1):
        best[i]=w[i]+max([c+best[j] for j,c in edges[i]] or [0])
    def sums(i):
        if not edges[i]:return [w[i]]
        return [w[i]+c+s for j,c in edges[i] for s in sums(j)]
    p=sums(0); paths+=len(p); dags+=1
    assert best[0]==max(p)
print("tag_checks=510 max_union=256 path_candidate_checks=1")
print(f"weighted_dags={dags} enumerated_paths={paths}")
