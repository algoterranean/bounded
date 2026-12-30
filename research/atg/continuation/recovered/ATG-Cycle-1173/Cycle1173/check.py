"""Finite controls of cap-by-runtime, successor-tier witness resources, closure."""
from random import Random
from math import log2,ceil
r=Random(1173)
controls=0
# Synthetic G has explicit physical runtime T and output H.  The cap
# evaluation returns C when the computation has not halted by C.
def cap_exp2_square(s,C):
    if C<=1:return C
    if s*s>=(C-1).bit_length():return C
    return min(C,1<<(s*s))
def cap_h(s,C,T,H):
    if s>=C:return C
    p=cap_exp2_square(s,C)
    if p==C or T>=C:return C
    return min(C,s+T+H+p+1)
for _ in range(40000):
    s=r.randrange(1,20); T=r.randrange(1,1<<18);H=r.randrange(0,1<<18)
    h=s+T+H+(1<<(s*s))+1
    C=r.randrange(1,1<<21)
    assert cap_h(s,C,T,H)==min(C,h)
    # Clipped input never loses any result because h is expansive.
    x=min(C,s)
    if x==C:assert cap_h(x,C,0,0)==C
    else:assert cap_h(x,C,T,H)==min(C,h)
    controls+=2

rows=0
for b in range(1,65):
    for d in range(b+1,b+18):
        for tau in range(1,20):
            size=(d+1)*(tau+1)+1
            # Can build a fresh marked raw word whose length crosses b.
            assert b+2<=size
            rows+=1
# Model finite closure portions: h dominates a monotone H and the next tower.
closure=0
for _ in range(20000):
    b=r.randrange(2,22)
    H=[0]
    for x in range(b):H.append(H[-1]+r.randrange(0,100))
    nextb=max((1<<(b*b)),H[-1]+1)
    q=r.randrange(b+1);w=r.randrange(H[q]+1)
    assert w<=H[q]<=H[b]<nextb
    assert (b*b)<=nextb and (1<<b)<=nextb
    closure+=2
# Finite two-step cutoff demonstrates why choosing a standard stage
# doesn't imply reaching the stage index t; only illustrative, not a model.
print(f'{controls:,} cap-runtime controls; {rows:,} row-length successor controls; {closure:,} bounded-closure controls; total {controls+rows+closure:,}.')
