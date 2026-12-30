from itertools import product
guard=0
for delta,bad,j in product((False,True),repeat=3):
    if delta and bad and not j: continue
    if delta and not j:
        assert not bad
    guard+=1
padding=0
for W in range(1,40):
    for K in range(W+1,W+5):
        for F in range(W+1):
            assert F != K
            padding+=1
rank=cycles=0
for g,j,h,b in product(range(12),repeat=4):
    if h<j<g:
        assert h<g
        rank+=1
    if g<j and j<=h<=b:
        assert not h<j
        cycles+=1
print(f'{guard} guard truth assignments; {padding} padded key exclusions; {rank} descending rank cases; {cycles} non-descending cutoff cases')
