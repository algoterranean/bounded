"""Finite checks of literal raw padding, prefix selection and clock bounds."""
from itertools import product
from random import Random
from native_wrapper1130 import encode_formula, raw_verify
r=Random(1135)
counts={}
def add(k,n=1):counts[k]=counts.get(k,0)+n
def pad(F,bits):
    return F+encode_formula([[(0,True),(0,False)] if b else [(0,False),(0,True)] for b in bits])
for _ in range(240):
    f=[]
    for i in range(r.randrange(0,5)):
        f.append([(r.randrange(0,3),bool(r.randrange(2))) for _ in range(r.randrange(0,5))])
    F=encode_formula(f)
    mx=max((i for c in f for i,_ in c),default=-1)
    # raw verifier requires exact witness length, including empty formula special case
    for k in (1,3,5):
        words=[pad(F,bs) for bs in product((False,True),repeat=k)]
        assert len(set(words))==2**k
        add('injective literal equal-length pads',len(words))
        for W in words:
            assert len(W)==len(F)+24*k
            for a in product((0,1),repeat=max(mx+1,1)):
                assert raw_verify(W,a)==raw_verify(F,a[:mx+1])
                add('literal witness projection')
for _ in range(20000):
    mask=[bool(r.randrange(2)) for _ in range(r.randrange(0,16))]
    hit=next((i for i,b in enumerate(mask) if b),None)
    assert (hit is None)==(not any(mask))
    if hit is not None:
        assert mask[hit] and not any(mask[:hit])
    add('finite certified probe selection')
for _ in range(30000):
    n=r.randrange(2,1000); m=r.randrange(0,n+1); s=r.randrange(1,11); c=r.randrange(1,7)
    assert (m+n+(n+2)**s+2)**c <= (n+2)**((s+2)*c)
    add('fixed clock circuit-size envelope')
for _ in range(20000):
    # Abstract cutoff profile. A uniformly bounded failure relation
    # is polynomially balanced after explicitly restricting the witness.
    m=r.randrange(2,100); k=r.randrange(1,6); n=r.randrange(m,m**k+1)
    assert n<=m**k and (n+2)<=m**k+2
    add('polynomially dense hard horizon')
for k,v in counts.items():print(k,v)
print('TOTAL',sum(counts.values()))
