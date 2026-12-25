"""Finite controls for PI-24. Bit 0 is the first column."""
import json
from itertools import product

def proj(row,pivots):
    return tuple((row>>p)&1 for p in pivots)

def check(width):
    stats=[0]*(width+1)
    def visit(rows,pivots):
        r=len(rows)
        stats[r]+=1
        images=[0]
        for x in rows:
            images+=[y^x for y in images]
        solutions={proj(v,pivots):v for v in images}
        assert len(solutions)==2**r
        for y in range(1<<width):
            residual=solutions[proj(y,pivots)]^y
            assert (not residual)==(y in images)
            if residual:
                assert not any(proj(residual,pivots))
                for i in range(width):
                    if (residual>>i)&1:
                        visit(rows+[y],pivots+[i])
    visit([],[])
    return stats

def signed(a,b):
    return any(all(x<0 or y<0 or x^y==s for x,y in zip(a,b)) for s in range(2))

families=[]
for d in (2,3,4):
    common=[(0,)+row for row in product(range(2),repeat=d)]
    separate=[tuple(1 if i==j else -1 for i in range(d)) for j in range(d)]
    assert all(signed(a,b)==(a==b) for a in common for b in common)
    assert all(signed(a,b) for a in separate for b in separate)
    families.append([len(common),len(separate)])
print(json.dumps(dict(pivot_histories={str(d):check(d) for d in (1,2,3)},families=families),indent=2))
