"""Actual old raw encoder/verifier controls for path-cover repair; no native machine or full LPV replay."""
from pathlib import Path
from itertools import product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1139_corrected_bound_bridge'))
from native_wrapper1130 import encode_formula,raw_verify
r=Random(1686)
checks=patches=keys=collisions=searches=0
for trial in range(180):
    M=r.randrange(1,6)
    gs=[]; vs=[]
    for n in range(M):
        if n and r.randrange(4)==0:
            i=r.randrange(n);gs.append(gs[i]);vs.append(vs[i]);continue
        v=r.randrange(1,6);vs.append(v)
        clauses=[[(v-1,1),(v-1,0)]]
        clauses += [[(r.randrange(v),r.randrange(2)) for _ in range(r.randrange(1,4))] for _ in range(r.randrange(0,6))]
        gs.append(encode_formula(clauses))
    def key(n,a):
        return gs[n]+tuple(b for i,bit in enumerate(a) for b in encode_formula([[(i,bit)]]))
    valid=[tuple(w for w in product((0,1),repeat=v) if raw_verify(gs[n],w)) for n,v in enumerate(vs)]
    bank=[(n,a,w) for n in range(M) for w in valid[n] for l in range(vs[n]+1) for a in [w[:l]]]
    r.shuffle(bank)
    table={};ledger=set()
    for n,a,w in bank:
        F=key(n,a)
        assert raw_verify(F,w);checks+=1
        if F in table:
            assert raw_verify(F,table[F]);checks+=1
            continue
        assert (n,w) not in ledger
        ledger.add((n,w));patches+=1
        for l in range(len(w)+1):
            K=key(n,w[:l]);assert raw_verify(K,w);checks+=1
            if K in table: collisions+=1
            else: table[K]=w;keys+=1
        for j,u in ledger:
            for l in range(len(u)+1):
                assert key(j,u[:l]) in table;checks+=1
        assert len(ledger)<=sum(map(len,valid))
    assert all(key(n,a) in table for n,a,w in bank)
    for n in range(M):
        if not valid[n]:continue
        a=()
        for i in range(vs[n]):
            a+= (0,) if key(n,a+(0,)) in table else (1,)
            assert key(n,a) in table;checks+=1
        assert raw_verify(gs[n],a);searches+=1
print('actual raw witness/path controls',checks,'fresh charges',patches,'new raw keys',keys,'literal key collisions',collisions,'greedy decision searches',searches)
