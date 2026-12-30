from itertools import product
systems=states=0
for n in range(1,5):
    for mask in range(1,1<<n):
        V=lambda s:bool(mask&(1<<s))
        feasible=[s for s in range(n) if V(s)]
        for gs in product(range(n+1), repeat=n):
            def N(x):
                y=gs[x]
                return y if V(y) and y<x else x
            for x in feasible:
                assert V(N(x))
                assert N(x)<=x
                if V(gs[x]) and gs[x]<x: assert N(x)!=x
                states+=1
            assert any(N(x)==x for x in feasible)
            assert not all(V(gs[x]) and gs[x]<x for x in feasible)
            systems+=1
# Candidate list repair across all small lists (invalid/out-of-range allowed)
portfolios=0
for mask in range(1<<4):
    for x in range(4):
        def valid(y):return bool(mask&(1<<y))
        for cs in product(range(5),repeat=3):
            selected=next((c for c in cs if valid(c) and c<x),x)
            if any(valid(c) and c<x for c in cs):
                assert valid(selected) and selected<x
            else: assert selected==x
            portfolios+=1
print(f'repaired PLS systems={systems}; feasible-state checks={states}; portfolio checks={portfolios}; all passed')
