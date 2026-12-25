"""Finite actual graph/matching/list/cut controls. No compactness simulation."""
from itertools import product
from collections import Counter

def run(q, bits):
    k=len(bits); t=q*(k+1)
    nxt=[q*(j+1)+(r+bits[j])%q if j<k else t for j in range(k+1) for r in range(q)]
    assert all(v<nxt[v]<=t for v in range(t))
    walk=[0]
    while walk[-1]!=t:walk.append(nxt[walk[-1]])
    residues=[v%q for v in walk[:-1]]
    assert residues==[sum(bits[:j])%q for j in range(k+1)]
    edges=[([v] if v else [])+[nxt[v]] for v in range(t)]
    # Exhaustively check all left-total selections on modest fixtures, independent of path.
    matchings=0
    for p in product(*edges):
        if len(set(p))!=t: continue
        matchings+=1
        moves=[v for v,w in enumerate(p) if v!=w]
        assert moves==walk[:-1]
        assert set(p)==set(range(1,t+1))
    assert matchings==1
    ct=Counter(graph=1,matching=matchings)
    for mask in range(1<<t):
        U=[v for v in range(t) if mask>>v&1]
        W=sorted(set(w for v in U for w in edges[v]))
        ordered=(U if not(mask&1) else U[1:]+[nxt[U[-1]]])
        assert len(ordered)==len(U)
        assert sorted(set(ordered))==ordered and set(ordered)<=set(W)
        assert len(W)>=len(U)
        ct['hall_subsets']+=1
        if mask&1:
            assert nxt[U[-1]] not in U
            ct['cuts']+=1
    if t<=8:
        valid_labels=[2*v for v in range(t)]+[2*v+1 for v in range(1,t+1)]
        min_cover=2*t
        e=[(2*v,2*w+1) for v in range(t) for w in edges[v]]
        for mask in range(1<<(2*t)):
            C={x for i,x in enumerate(valid_labels) if mask>>i&1}
            if all(a in C or b in C for a,b in e):
                assert len(C)>=t
                min_cover=min(min_cover,len(C))
                ct['covers']+=1
        assert min_cover==t
    flow={v: int(v in walk[:-1]) for v in range(t)}
    for v in range(1,t):
        assert flow[v]==sum(flow[u] for u in range(t) if nxt[u]==v)
    assert sum(flow[u] for u in range(t) if nxt[u]==t)==1
    ct['flows']+=1
    return ct

total=Counter()
for q in [2,3]:
    for n in range(5):
        for bits in product([0,1],repeat=n): total.update(run(q,bits))
print('PI927 PASS',dict(total))
