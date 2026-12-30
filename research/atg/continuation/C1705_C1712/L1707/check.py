from itertools import product
from random import Random
r=Random(1707)
# Finite approximations to alternating matched-pair chain.
# Old finite diagrams are embedded in a larger matching by spare pairs.
n=40; controls=positives=0
for i in range(15):
    pairs={(j,j) for j in range(n+i)}
    isol=n+i
    S_keys=list(range(n+i+1)); S_wits=list(range(n+i))
    assert any(not any((x,y) in pairs for y in S_wits) for x in S_keys)
    for _ in range(200):
        keys=[r.randrange(n+i+1) for _ in range(4)]
        ws=[r.randrange(n+i) for _ in range(4)]
        fresh=next(j for j in range(n+i) if j not in keys and j not in ws)
        rep=[fresh if x==isol else x for x in keys]
        assert [[x==y for y in keys] for x in keys]==[[x==y for y in rep] for x in rep]
        assert [[(x,y) in pairs for y in ws] for x in keys]==[[(x,y) in pairs for y in ws] for x in rep]
        controls+=1
    M_next=pairs|{(isol,isol)}
    assert all(any((x,y) in M_next for y in S_keys) for x in S_keys)
    assert pairs<=M_next
    positives+=len(S_wits)
# Basic signed witness freezing and stronger-totality obstruction finite truth table.
logic=0
for positive,cert,oldmiss,neww,reflect in product((False,True),repeat=5):
    if cert and not(positive and cert): assert not positive
    reflection_actual=(not neww) or (not oldmiss)
    if reflect==reflection_actual:
        assert not (oldmiss and neww and reflect)
    logic+=1
print('matched finite existential diagram controls',controls,'retained positive edge controls',positives,'Boolean pattern controls',logic)
