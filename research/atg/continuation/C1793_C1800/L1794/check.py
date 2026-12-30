import random,itertools
rng=random.Random(1794)
# Each disjunct is an actual small propositional truth function over a
# disjoint pair of variables. Include at least one genuinely tautological
# disjunct. The actual complement conjunction has assignments exactly when
# all OTHER disjuncts have genuine falsifiers.
rounds=route=taut=merges=0
for _ in range(10000):
    m=rng.randrange(1,8)
    tabs=[[bool(rng.getrandbits(1)) for _ in range(4)] for _ in range(m)]
    tabs[rng.randrange(m)]=[True]*4
    for i in range(m):
        false=[v for v,t in enumerate(tabs[i]) if not t]
        others=[[v for v,t in enumerate(tab) if not t] for j,tab in enumerate(tabs) if j!=i]
        g_sat=all(others)
        if false:
            assert not g_sat # a genuine teacher falsifier certifies complement UNSAT
            route+=1
        else: taut+=1
        if g_sat:
            # Concrete disjoint packed counterexample for complements.
            packed=[a[0] for a in others]
            assert all(not tabs[j][packed[j-(j>i)]] for j in range(m) if j!=i)
            assert all(tabs[i]);merges+=1
        rounds+=1
# Disjointness is essential, e.g. x OR not x is tautological but each
# component has a falsifier; cannot merge them because same variable.
assert all(bool(a) or not bool(a) for a in (0,1))
assert not bool(0) and bool(1)
# Union soundness and common hard output finite abstraction.
union=0
for _ in range(8000):
    m=rng.randrange(1,30); modes=rng.randrange(1,15)
    positive={j for j in range(m) if rng.randrange(2)}
    hard=next(iter(set(range(m))-positive),m)
    sets=[{j for j in range(m) if j not in positive and j!=hard and rng.randrange(2)} for _ in range(modes)]
    U=set().union(*sets)
    assert not (U & positive)
    if hard<m:
        assert hard not in U and all(hard not in s for s in sets)
    union+=1
caps=0
for n in range(1,40):
    for f in range(1,40):
        xwidth=n**2+2; old=(xwidth+f+2)**3
        wrap=(old+xwidth+f+n+2)**2
        bigger=(n+f+2)**14
        assert wrap<=bigger
        caps+=1
print(f'{rounds} disjoint complement controls ({route} teacher routes, {taut} taut choices, {merges} packed complement witnesses); {union} union modes; {caps} cross-degree caps')
