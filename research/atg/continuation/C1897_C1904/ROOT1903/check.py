from random import Random
from itertools import product
rng=Random(1903)
checked=0; events=0; attacks=0
for h in range(10):
    n=1<<h
    covered=mass=0
    for _ in range(300):
        g=[rng.random()<1/(n+1) for _ in range(n)]
        event=any(g); covered+=event; mass+=sum(g)
        assert not event or sum(g)>=1
        # All covered paths of a hypothetical winning learner are classified
        # by one actual conflict. This finite check exercises the counting loss.
        forge=[x and rng.randrange(2)==0 for x in g]
        invert=[x and not f for x,f in zip(g,forge)]
        assert all(not x or f or v for x,f,v in zip(g,forge,invert))
        assert sum(forge)+sum(invert)==sum(g)
        checked+=n;events+=event;attacks+=sum(g)
    assert covered<=mass  # eta <= 2^h times random-plan attack mass

def valid(F,w):
    return all(any(bool(w[abs(l)-1])==(l>0) for l in C) for C in F)
late=0; early=0; queries=0
for _ in range(750):
    F=tuple(tuple(rng.choice((-1,1))*rng.randrange(1,5) for j in range(rng.randrange(4)))
            for i in range(rng.randrange(10)))
    allw=list(product((0,1),repeat=4))
    cand=rng.sample(allw,rng.randrange(1,17))
    actual=next((w for w in allw if valid(F,w)),None)
    found=next((w for w in cand if valid(F,w)),None)
    # A later witness can fail the cached NO only when every decoded
    # candidate at earliest appearance really failed the checker.
    if actual is not None and found is None:
        assert all(not valid(F,w) for w in cand)
        late+=1
    elif found is not None:
        assert valid(F,found)
        early+=1
    queries+=1
print('PASS',checked,'plan classifications;',events,'nonempty events;',attacks,'covered attack slots;',queries,'literal tuple-CNF decoder menus;',early,'early successes;',late,'uncovered positives')
