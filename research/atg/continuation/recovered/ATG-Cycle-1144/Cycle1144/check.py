from itertools import product

# A finite KPT game with two rounds, three candidates, and three challenges.
games=wins=0
for bits in product((False,True), repeat=9):
    R=lambda c,x: bits[3*c+x]
    for c in range(3):
        for d in product(range(3), repeat=3):
            games+=1
            if all(R(c,x) or R(d[x],y) for x in range(3) for y in range(3)):
                wins+=1
                assert any(all(R(e,x) for x in range(3)) for e in set((c,)+d))

# 4 assignments, encoded by leaves 0..3. A decision oracle answers
# existence below each of 7 binary tree prefixes, including root.
# Search tries a portfolio separately, verifies its completed witness.
def truth(mask):
    return (bool(mask), bool(mask&3),bool(mask&12),
            *(bool(mask&(1<<j)) for j in range(4)))
def search(oracle):
    if not oracle[0]: return None
    left=oracle[1]
    if left: return 0 if oracle[3] else 1
    return 2 if oracle[5] else 3
oracles=list(product((False,True),repeat=7))
n=0
for mask in range(16):
    for o in oracles:
        for good in (truth(mask),):
            candidates=[search(o),search(good)]
            result=any(a is not None and (mask&(1<<a)) for a in candidates)
            assert result == bool(mask)
            n+=1
# The pointwise covering pair yes/no fails to find the unique witness 01
# when each is used to drive its own search.
mask=2
assert all(any(o[j]==truth(mask)[j] for o in ((True,)*7,(False,)*7)) for j in range(7))
assert not any(a is not None and mask&(1<<a) for a in map(search, ((True,)*7,(False,)*7)))
print(f'KPT games={games}, winning={wins}; portfolio controls={n}; pointwise counterexample passed')
