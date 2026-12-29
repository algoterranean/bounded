import itertools, random
rng=random.Random(1748)
# A fixed proof roster at each grade may end with a forbidden-message forgery,
# or produce another genuine witness-bearing bad state strictly lower in grade.
# Grade zero has no source. Random finite paths test strict descent, not crypto.
paths=0
for j in range(1,65):
    for _ in range(500):
        h=j; steps=0
        while h:
            if rng.randrange(4)==0:
                break
            k=rng.randrange(h)
            nxt=rng.randrange(k+1)
            assert nxt<=k<h
            h=nxt; steps+=1
        assert steps<=j
        paths+=1
# Finite safe-grade window and positive signature just beyond its boundary.
windows=0
for r in range(150):
    bad=r+1
    for k in range(r+1):
        assert all(j!=bad for j in range(k+1))
        assert bad!=k
        windows+=1
    assert bad>r
# Standard authorizations captured by a common finite upper cutoff;
# check complete coverage and safety in an actual finite coded roster.
menus=0
for n in range(1,9):
    for statuses in itertools.product((0,1), repeat=n):
        accepted=[(i+1,i) for i,x in enumerate(statuses) if not x]
        bad=(n+1, next((i for i,x in enumerate(statuses) if x),0))
        roster=accepted+[bad]
        assert all(not statuses[i] for j,i in roster if j<=n)
        assert {i for j,i in roster if j<=n}=={i for i,x in enumerate(statuses) if not x}
        menus+=1
print(f'{paths} descending proof paths; {windows} finite rank windows; {menus} safe cutoff finite menus')
# Finite window analog: independent external safe grade threshold,
# least actual bounded bad grade, then all smaller-grade bad pairs excluded.
least_controls=0
for n in range(1,11):
    for mask in range(1<<n):
        bad={j+1 for j in range(n) if mask>>j&1}
        r=min(bad) if bad else n+1
        b=r-1
        assert not any(j<=b for j in bad)
        least_controls+=1
print(f'{least_controls} least-bad cutoff controls')
