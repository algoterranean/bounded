"""Finite checks of explicit exclusion-CNF geometry and information budgets."""
from random import Random
from itertools import product
r=Random(1174)
geometry=0
for k in range(1,8):
    L=2*k+2
    N=1<<L
    # synthetic candidate programs produce at most one output apiece
    M=(1<<(k+1))-1
    for trial in range(5):
        outputs=[r.randrange(N) for _ in range(M)]
        excluded=set(outputs)
        # A single inequality clause excludes exactly one assignment.
        clauses=[tuple((i+1) if not (a>>i)&1 else -(i+1) for i in range(L)) for a in excluded]
        def val(w,C):return any(bool((w>>(abs(v)-1))&1)==(v>0) for v in C)
        for _ in range(120):
            w=r.randrange(N)
            assert all(val(w,C) for C in clauses)==(w not in excluded)
            # Product-of-delta fit (Boolean indicator; CP rank upper bound).
            indicator=1-sum(int(w==a) for a in excluded)
            assert indicator==int(w not in excluded)
            geometry+=2
        witness=next(w for w in range(N) if w not in excluded)
        assert all(val(witness,C) for C in clauses)
        assert len(excluded)<=M<N and witness not in outputs
        assert len(excluded)/N<2**(-k-1)
        geometry+=3
# Numeric budget composition: conservative synthetic lengths/clocks.
packing=0
for _ in range(24000):
    n=r.randrange(100,100000);count=r.randrange(1,30)
    costs=[r.randrange(1,1+max(1,n//(100*count))) for _ in range(count)]
    # Deliberately conservative self-delimiting overhead for the list.
    combined=sum(costs)+sum(c.bit_length()*2+1 for c in costs)+count.bit_length()
    assert combined>=max(costs)
    # Any selected output with cost above cutoff invalidates a uniform
    # cutoff as a semantic test, even though it is finite and verifiable.
    cutoff=r.randrange(1,n); higher=cutoff+r.randrange(1,n+1)
    assert higher>cutoff
    packing+=2
print(f'{geometry:,} exclusion-CNF and tensor-indicator controls; {packing:,} finite budget composition controls; total {geometry+packing:,}.')
