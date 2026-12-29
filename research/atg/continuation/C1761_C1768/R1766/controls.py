from itertools import product
checks=0
# Exact exposed rank bounds for live projected grade fields and fresh height.
for B in range(1,13):
    for D in range(0,7):
        grades=[1 << (B+1+h) for h in range(D+1)]
        for h,r in enumerate(grades):
            assert r.bit_length()==B+h+2
            for s in range(1,1<<B):
                assert 2*s<r
                checks+=1
            for hh in range(h):
                assert 2*grades[hh]<=r
                checks+=1
# Verify same finite exposed grade cap fails for maximal inherited grade,
# independent of actual length of child proof metadata.
for bits in range(2,15):
    s=(1<<bits)-1
    assert 2*s>s
    assert (2*s).bit_length()>bits
    checks+=1
# Binary clock size for NEXP reduction: writing 2^(n^d) needs n^d+1 bits.
for n,d in product(range(1,12),range(1,5)):
    t=1<<(n**d)
    assert t.bit_length()==n**d+1
    checks+=1
print('passed',checks,'exact rank-width and binary-clock arithmetic checks')
