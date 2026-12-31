"""Actual native query word readback, raw negative-unit Val equivalence."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3451)
cases=assignments=positives=negatives=readbits=steps=0
suffix=tuple(x for tok in [0,3,4,5,1] for x in N.bits(tok,3))
assert {i for i,b in enumerate(suffix) if b}=={4,5,6,9,11,14}
mark=lambda b:(1<<len(b))|sum(int(x)<<i for i,x in enumerate(b))
for q in (1,2,3):
    E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    fixtures=[]
    for cap in range(6):
        for desired in (0,1):
            w=tuple(rng.randrange(2) if j else desired for j in range(cap+1))
            C=[[(cap,bool(w[cap]))]]
            if cap: C.append([(0,bool(desired)),(cap,bool(w[cap]))])
            C.extend([[(rng.randrange(cap+1),bool(rng.randrange(2))) for _ in range(3)] for _ in range(3)])
            fixtures.append((cap,C))
        fixtures.append((cap,[[(cap,True)],[(cap,False)]]))
    for cap,C in fixtures:
        F=N.encode_formula(C);n=len(F);mx=cap+1;base=mx+2
        M=N.Machine(F,2,T.q,T.decode_literal)
        while M.s!=23:
            M.step()
            assert M.t<100000
        assert M.head==[0,mx+1] and M.h==n+1 and not M.out
        assert M.tapes[1].get(base+n+15)==2
        payload=tuple(M.tapes[1].get(base+i,0) for i in range(n+15))
        assert payload==F+suffix and all(x in (0,1) for x in payload)
        V=mark(payload)
        assert V.bit_length()==n+16 and V==(mark(F)^(1<<n))+(mark(suffix)<<n)
        assert all(((V>>i)&1)==x for i,x in enumerate(payload))
        for w in product((0,1),repeat=mx):
            valid=N.raw_verify(payload,w)
            expect=N.raw_verify(F,w) and not w[0]
            assert valid==expect
            assignments+=1;positives+=valid;negatives+=not valid
        cases+=1;readbits+=len(payload);steps+=M.t
print("actual sealed first negative-unit readback",cases,"physical payload bits",readbits,
      "historical Val equivalences",assignments,"child YES",positives,"child NO",negatives,"physical steps",steps)
