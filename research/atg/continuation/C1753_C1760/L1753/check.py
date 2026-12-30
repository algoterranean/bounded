import random
rng=random.Random(1753)
controls=0
for _ in range(20000):
    n=rng.randrange(1,80)
    # None = positive; natural numbers = minimum authorization grade for negatives
    rows=[(rng.randrange(1,8), None if rng.randrange(3)==0 else rng.randrange(1,100)) for _ in range(n)]
    k=rng.randrange(1,8)
    negatives=[g for size,g in rows if size<=k and g is not None]
    R=max(negatives,default=0)
    assert all(g<=R for g in negatives)
    for _ in range(4):
        r=rng.randrange(100)
        assert all(g<=r for g in negatives)==(r>=R)
    # Every negative at the window's certified grade lies below a larger cutoff.
    b=R+rng.randrange(1,100)
    assert all(g<b for g in negatives)
    controls+=1
fresh=0
for _ in range(5000):
    grades=[rng.randrange(1,1000) for _ in range(rng.randrange(1,100))]
    chosen=[]
    r=0
    while True:
        new=next((idx for idx,g in enumerate(grades) if g>r),None)
        if new is None: break
        assert new not in chosen
        chosen.append(new);r=grades[new];fresh+=1
    assert max(grades)<=r
windows=0
for n in range(1,12):
    for mask in range(1<<n):
        bad={j for j in range(n) if mask>>j&1}
        for b in range(n):
            if not any(j<=b for j in bad):
                assert all(j>b for j in bad)
            windows+=1
print(f'{controls} uniform window controls; {fresh} strictly fresh grade candidates; {windows} bounded unsafe cutoff controls')
