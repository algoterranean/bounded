"""Finite paid descriptor exact partition refinement.

States numbered by explicit caller; every edge has a supplied legal label.
Never collapse based on representative successor list before refinement.
"""
def partition(keys):
    seen={}; out={}
    for h,k in keys.items():
        if k not in seen:seen[k]=len(seen)
        out[h]=seen[k]
    return out

def refine(obs,edges):
    assert set(obs)==set(edges)
    assert all(t in obs for es in edges.values() for a,t in es)
    old=partition(obs); rounds=[len(set(old.values()))]
    while True:
        pattern={h:(old[h],frozenset((a,old[t]) for a,t in edges[h])) for h in obs}
        new=partition(pattern)
        n=len(set(new.values()))
        assert n>=rounds[-1]
        if n==rounds[-1]:
            # Deterministic first representative IDs may not be stable in
            # arbitrary ordering; equality of partitions (not IDs) matters.
            assert all((new[h]==new[g])==(old[h]==old[g]) for h in obs for g in obs)
            break
        old=new;rounds.append(n)
        assert n<=len(obs)
    blocks={c:[h for h in obs if new[h]==c] for c in set(new.values())}
    qobs={c:obs[hs[0]] for c,hs in blocks.items()}
    qedges={c:frozenset((a,new[t]) for a,t in edges[hs[0]]) for c,hs in blocks.items()}
    lift={}
    for c,hs in blocks.items():
        for h in hs:
            assert obs[h]==qobs[c]
            assert frozenset((a,new[t]) for a,t in edges[h])==qedges[c]
            for a,d in qedges[c]:
                t=next(t for aa,t in edges[h] if aa==a and new[t]==d)
                lift[h,a,d]=t
                assert (a,t) in edges[h]
    return new,qobs,qedges,lift,rounds

def verify_partition(obs,edges,q):
    """Exact semantic test for a proposed arbitrary quotient partition."""
    for h in obs:
        for g in obs:
            if q[h]==q[g] and (obs[h]!=obs[g] or
                {(a,q[t]) for a,t in edges[h]}!={(a,q[t]) for a,t in edges[g]}):
                return False
    return True
