from itertools import product, combinations
from pathlib import Path
from random import Random
# Reuse only the actual Z1571 marked raw bank compiler definitions.
p=Path(__file__).resolve().parents[2]/'C1569_C1576'/'Z1571'/'check.py'
exec(compile(p.read_text().split('bankchecks=fullchecks=maskchecks=0')[0].replace('HERE=Path(__file__).resolve().parent',f'HERE=Path({str(p.parent)!r})'),str(p),'exec'))
rng=Random(1647)
fixtures=lifts=projections=facechecks=near=0
for _ in range(80):
    m=rng.randrange(2,5)
    allsub=[frozenset(i for i in range(m) if mask>>i&1) for mask in range(1<<m)]
    Eall=[S for S in allsub if len(S)>=2]
    proposed=rng.sample(Eall,rng.randrange(1,min(5,len(Eall))+1))
    edges=sorted([E for E in proposed if not any(F<E for F in proposed)],key=lambda e:(len(e),tuple(sorted(e))))
    # Each independent primitive is a genuine one-bit SAT raw unit.
    truth=tuple(rng.randrange(2) for _ in range(m))
    com=[((j,truth[j]),) for j in range(m)]
    tags=range(m,m+len(edges))
    G=[tuple((t,1) for t in tags)]
    for a,b in combinations(tags,2): G.append(((a,0),(b,0)))
    for t,E in zip(tags,edges):
        for j in E:G.append(tuple([(t,0)]+list(com[j])))
    G=tuple(G);H,B,n,k,cleaned=compileH(G);raw=N.encode_formula(H)
    for t,E in zip(tags,edges):
        v=tuple(truth[j] if j in E else 0 for j in range(m))+tuple(int(x==t) for x in tags)
        assert val(G,v) and N.raw_verify(raw,v+(0,)*k)
        lifts+=1
    for v in product(range(2),repeat=m+len(edges)):
        if val(G,v):
            selected=[E for t,E in zip(tags,edges) if v[t]]
            assert len(selected)==1 and all(v[j]==truth[j] for j in selected[0])
            assert N.raw_verify(raw,v+(0,)*k)
            projections+=1
    for S in allsub:
        face=not any(E<=S for E in edges)
        assert face==all(bool(E-S) for E in edges)
        facechecks+=1
    # Independently check actual near bank entries on modest prefix.
    for w in B[:min(5,len(B))]:
        assert sum(not val([c],w) for c in H)==1
        assert not N.raw_verify(raw,w)
        near+=1
    fixtures+=1
print(f"{fixtures} actual banked forbidden-family circuits; {lifts} selected-edge witness lifts; {projections} zero-switch raw projections; {facechecks} face/nonface controls; {near} genuine near-bank controls.")
