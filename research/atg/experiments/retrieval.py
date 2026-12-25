"""D17. Construct linear hashes by conditional expectation on small fixed sets."""
from itertools import combinations
from collections import Counter
import json
def addr(key, rows):
    return sum(((key & row).bit_count()%2)<<i for i,row in enumerate(rows))

def level(keys,u,bits):
    # Minimize the expected number of colliding pairs, keeping exact ratios.
    rows=[]
    residual=[a^b for a,b in combinations(keys,2)]
    for _ in range(bits):
        row=0
        for j in range(u):
            def twice_expect(z):
                return sum(1 if d>>(j+1) else 2*int((d&z).bit_count()%2==0)
                           for d in residual)
            row=min([row,row+(1<<j)],key=twice_expect)
        rows.append(row)
        residual=[d for d in residual if (row&d).bit_count()%2==0]
    return rows

def build(S,u):
    layers=[]
    T=set(S)
    while T:
        b=(4*len(T)-1).bit_length()
        H=level(sorted(T),u,b)
        C=Counter(addr(k,H) for k in T)
        singles={k for k in T if C[addr(k,H)]==1}
        assert 2*len(singles)>=len(T)
        layers.append((H,{addr(k,H):S[k] for k in singles}))
        T-=singles
    return layers

def test(keys,u):
    S={k:(k*k+3*k+7)%11 for k in keys}
    layers=build(S,u)
    assert sum(2**len(h) for h,_ in layers)<=16*len(S)
    for k,v in S.items():
        assert next(tab[addr(k,h)] for h,tab in layers if addr(k,h) in tab)==v
    return len(layers)

counts=Counter()
for t in range(6):
    for S in combinations(range(16),t): counts[test(S,4)]+=1
# Wider addresses test noninjective first layers as well.
for p in range(100):
    S=[(x*x*16+71*x+p*(2*x+1))%65536 for x in range(30+p%20)]
    counts[test(S,16)]+=1
# Two 5-dimensional complementary subspaces have 63 elements in union.
# Their differences cover all ten bits, so an 8-row first hash must collide.
axes=set(range(32))|{j<<5 for j in range(32)}
forced=test(axes,10)
assert forced>=2
counts[forced]+=1
print(json.dumps(dict(case_count=sum(counts.values()),layers=counts),sort_keys=True,indent=2))
