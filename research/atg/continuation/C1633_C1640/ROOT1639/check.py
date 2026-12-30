"""Finite hard-support abstraction and concrete checked relative transport fixtures."""
import random,itertools
# A finite proxy ideal: easy sets contained in a specified E. Enumerate partition
# and deletion operations, including overlapping certificate-success cells.
rng=random.Random(1639)
checks=partitions=discard=0
for _ in range(600):
    U=set(range(12)); E={x for x in U if rng.randrange(3)==0}
    S={x for x in U if rng.randrange(2)}
    if S<=E: continue
    Bad={x for x in E if rng.randrange(2)}
    assert not (S-Bad)<=E; discard+=1
    k=rng.randrange(1,7)
    cells=[set() for j in range(k)]
    for x in S:
        cells[rng.randrange(k)].add(x)
        for j in range(k):
            if rng.randrange(6)==0: cells[j].add(x)
    assert set.union(*cells)==S
    hard=[j for j,c in enumerate(cells) if not c<=E]
    assert hard
    first=[];seen=set()
    for c in cells:first.append(c-seen);seen|=c
    assert set.union(*first)==S and any(not c<=E for c in first)
    partitions+=1
    # chosen earliest phase: failures must lie in easy subset if each produces J
    H=next(c for c in first if not c<=E)
    bad=H&E
    assert not (H-bad)<=E
    checks+=k
# Fixture: A and F clauses from actual raw variables; identity/projection
# transport into A for F=A∧tag; any false NO actual w supplies witness for A.
def val(C,w):
    return all(any(w[abs(l)-1]==(l>0) for l in c) for c in C)
clauses=[[-1],[1],[-2],[2],[1,-2],[-1,2],[1,2],[-1,-2],[]]
actual=badno=0
for mask in range(1<<len(clauses)):
    A=[c for i,c in enumerate(clauses) if (mask>>i)&1]
    F=A+[[3,-3]]
    for w in itertools.product((0,1),repeat=3):
        if val(F,w):
            assert val(A,w[:2])
            badno+=1
        actual+=1
print(f"{partitions} hard-support finite partitions; {discard} easy deletions; {checks} finite earliest-phase cells; {actual} raw witness-transport checks; {badno} genuine false-NO-to-anchor projections.")
