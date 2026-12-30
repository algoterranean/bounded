from itertools import product
from pathlib import Path
from random import Random
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1569_C1576'/'Z1571'/'check.py'
# Reuse just original bank definitions, not its previous controls.
exec(compile(p.read_text().split('bankchecks=fullchecks=maskchecks=0')[0].replace('HERE=Path(__file__).resolve().parent',f'HERE=Path({str(p.parent)!r})'),str(p),'exec'))
rng=Random(1614); cases=bankrows=projs=classchecks=0
for _ in range(120):
    n=rng.randrange(1,4)
    G=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(4))) for _ in range(rng.randrange(5)))
    H,B,n,m,F=compileH(G); raw=N.encode_formula(H)
    gw=[x for x in product(range(2),repeat=width(G)) if val(G,x)]
    hw=[x for x in product(range(2),repeat=n+m) if N.raw_verify(raw,x)]
    assert bool(gw)==bool(hw)
    for j,w in enumerate(B):
        assert [i for i,c in enumerate(H) if not val([c],w)]==[j]
        assert not N.raw_verify(raw,w); bankrows+=1
    for w in hw:
        assert not any(w[n:]) and val(G,w[:width(G)]);projs+=1
    # Small finite sound CR fixture: negative cert is complete checked truth table.
    # Different finite candidate rosters may find neither side; never wrong.
    allwords=list(product(range(2),repeat=n+m))
    for _ in range(8):
        cand=[rng.choice(allwords) for _ in range(rng.randrange(5))]
        claimed=[rng.randrange(2) for _ in allwords]
        positive=any(N.raw_verify(raw,w) for w in cand)
        negative=(not any(claimed) and all(bool(c)==bool(N.raw_verify(raw,w)) for c,w in zip(claimed,allwords)))
        assert not(positive and negative)
        assert not positive or bool(gw)
        assert not negative or not gw
        classchecks+=1
    cases+=1
print('actual critical bank formulas',cases,'bank rows',bankrows,'genuine projections',projs,'finite checked classifier rosters',classchecks)
