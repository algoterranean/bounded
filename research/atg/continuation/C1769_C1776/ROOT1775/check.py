from random import Random
rng=Random(1775)
steps=extra_count=0
for _ in range(3000):
    L=rng.randrange(1,501);extras=[]
    if rng.randrange(2): extras.append(L)
    while L>1:
        assert all(e>=L for e in extras)
        child=rng.randrange(1,L)
        assert child not in extras
        if rng.randrange(2): # failed full readout
            extras.append(child);extra_count+=1
        L=child
        assert all(e>=L for e in extras)
        steps+=1
# Discrete finite prefix model of the readout witness: f_b has a minimum
# full tag b+1. Each candidate collection W in prefix is defeated by f_W;
# allowing higher tag outside prefix represents pointwise completeness.
tests=0
for width in range(1,257):
    f=list(range(width+1))
    minima={b:b+1 for b in f}
    assert all(minima[b] is not None for b in f)
    for w in range(width):
        assert minima[w]>w
        tests+=1
print(dict(descending_runs=3000,strict_transitions=steps,extra_queries=extra_count,finite_window_obstructions=tests))
