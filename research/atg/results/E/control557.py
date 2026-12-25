"""Synthetic controls of nonmonotone boundary search, weighted DP, and
impossible-row descent. No actual PV solve, native W, or EF checking."""
from itertools import product
from random import Random
from math import ceil,log2
rng=Random(557)
truth_cases=weighted_cases=threshold_cases=0
for L in range(1,10):
    for _ in range(25):
        w=[rng.randrange(10) for i in range(L+1)]
        z=[rng.randrange(10) for i in range(L)]
        D={}; K={}
        for i in range(L): D[i,i+1]=z[i]
        for length in range(2,L+1):
            for i in range(L-length+1):
                j=i+length
                D[i,j],K[i,j]=min((w[k]+max(D[i,k],D[k,j]),k)
                                   for k in range(i+1,j))
        worst=thresh_worst=0
        for interior in product((0,1),repeat=L-1):
            vals=(1,)+interior+(0,)
            i,j=0,L; cost=queries=0
            while j-i>1:
                k=K[i,j]; cost+=w[k]
                if vals[k]:i=k
                else:j=k
            assert vals[i] and not vals[j];cost+=z[i]
            assert cost<=D[0,L];worst=max(worst,cost);weighted_cases+=1
            if all(a>=b for a,b in zip(vals,vals[1:])):
                thresh_worst=max(thresh_worst,cost);threshold_cases+=1
            i,j=0,L
            while j-i>1:
                k=(i+j)//2;queries+=1
                if vals[k]:i=k
                else:j=k
            assert vals[i] and not vals[j] and queries<=ceil(log2(L));truth_cases+=1
        assert worst==D[0,L] and thresh_worst==D[0,L]

# Path bags {i,i+1}, local unary/binary forbidden row combinations.
# A viable assignment must satisfy local row constraints and have compatible
# viable child assignment. From root zero, descend using actual row values.
systems=unsat=descents=0
for _ in range(350):
    n=rng.randrange(2,8)
    bags=[(i,i+1) for i in range(n-1)]
    allowed=[{a for a in product((0,1),repeat=2) if rng.random()>.45} for _ in bags]
    viable=[set() for _ in bags]
    for i in reversed(range(len(bags))):
        viable[i]={a for a in allowed[i] if i==len(bags)-1 or any(a[1]==b[0] for b in viable[i+1])}
    systems+=1
    exact=any(all((v[i],v[i+1]) in allowed[i] for i in range(n-1)) for v in product((0,1),repeat=n))
    assert bool(viable[0])==exact
    if exact:continue
    unsat+=1
    for v in product((0,1),repeat=n):
        tested=set()
        for i,bag in enumerate(bags):
            tested.update(bag); a=(v[i],v[i+1])
            assert a not in viable[i]
            if a not in allowed[i]:break
            assert i+1<len(bags) and not any(a[1]==b[0] for b in viable[i+1])
        else:raise AssertionError("no violation")
        assert len(tested)<=2*(i+1)
        descents+=1
print(f"boundary_cases={truth_cases} weighted_cases={weighted_cases} threshold_cases={threshold_cases}")
print(f"choice_systems={systems} unsat_systems={unsat} actual_row_descents={descents}")
