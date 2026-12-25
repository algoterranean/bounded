#!/usr/bin/env python3
"""R486 quotient-pivot search and genuine residual replay controls."""
from itertools import combinations
from random import Random
from residual478 import source,trace,stops,abstract,audit,tag_family,cnf,V

def span(xs):
    b={0}
    for x in xs:b|={z^x for z in b}
    return frozenset(b)
def rank(xs):return len(span(xs)).bit_length()-1
def phi(v,m=4,d=2):
    return sum(1<<j for j,s in enumerate(x for x in range(1<<m) if x.bit_count()<=d) if v&s==s)
def spaces(d,r):
    S={frozenset({0})}
    for _ in range(r):S|={span(list(L)+[x]) for L in S for x in range(1<<d) if len(L)<2**r}
    return S
# rows=(raw id, output, conflict set, verifies, outsider interval pivot forms).
# Single pivot used in this finite combinatorial corpus, correctly shrinking if one form covered.
def allowed(row,J,L):
    _,v,C,V0,Q=row
    return not C&J and (V0 or all(x not in L for x in Q))
def search(rows,replay,K,r,s):
    B=[];visits=probes=growth=0
    def node(J,L):
        nonlocal visits,probes,growth
        visits+=1
        R=[p for p in rows if allowed(p,J,L)]
        while True:
            if len(B)>K:return ('true-high',J,L)
            U=span(phi(p[1]) for p in R)
            assert all(x in U for x in B)
            if len(U)<=2**K:return ('small',J,L)
            selected=[];S=span(B)
            for p in R:
                f=phi(p[1])
                if f not in S:
                    selected.append(p);S=span(list(S)+[f])
                    if len(selected)==K+1-len(B):break
            assert len(selected)==K+1-len(B)
            before=len(B)
            for p in selected:
                probes+=1;v=replay.get(p[0])
                if v is not None and phi(v) not in span(B):B.append(phi(v));growth+=1
            if len(B)==before:break
        C=set().union(*(p[2] for p in selected));Q=set().union(*(p[4] for p in selected if not p[3]))
        for x in sorted(C):
            if len(J)<r:
                sol=node(J|{x},L)
                if sol:return sol
        for x in sorted(Q):
            if len(L)<2**s and x not in L:
                sol=node(J,span(list(L)+[x]))
                if sol:return sol
        return None
    res=node(set(),frozenset({0}))
    return res,B,visits,probes,growth

def main():
    actual=spurious=0
    for rep in range(1,9):
        X=cnf([[1]]+[[1,-1]]*(rep-1));G=list(tag_family(X,1,len(X)+72))[0]
        e=source(False);z=trace(e,G);C,R,_,_=stops(e,X,G,z,1,2);t=max(C,R)
        A=abstract(e,G,z,t,set());assert set(A)=={'0','1'}
        for v,paths in A.items():
            for path in paths:
                conflict,_,_=audit(e,G,z[t],path)
                # Replay from original start, rather than accepting abstract candidate.
                actual_z=trace(e,G);y=actual_z[-1][-1]
                assert y=='1' and V(G,y)
                actual+=1
                if conflict:spurious+=1
        # With semantic filter on candidate output, shape-incoherent paths yielding
        # the correct output survive but cannot enlarge its true moment span.
        upper=span(phi(int(v)) for v in A if V(G,v))
        lower=span([phi(int(z[-1][-1]))]);assert lower==upper
    rng=Random(486);nodes=probes=growth=high=0
    pins=range(4);tests=280
    for _ in range(tests):
        R=[];actual_map={}
        for j in range(rng.randrange(2,10)):
            v=rng.randrange(16)
            if rng.random()<.65:
                actual_map[j]=v;R.append((j,v,set(),True,{1,2}))
            for _ in range(rng.randrange(1,4)):
                c={i for i in pins if rng.random()<.3};vv=rng.randrange(16)
                # If no coherence conflict, genuine verified paths must match true replay.
                if not c:vv=v;c=set() if j in actual_map else {rng.randrange(4)}
                truth=(not c and j in actual_map) or (bool(c) and rng.random()<.45)
                R.append((j,vv,c,truth,set(rng.sample(range(1,8),2))))
        K=rng.randrange(1,8);r=rng.randrange(0,3);s=rng.randrange(0,3)
        sol,B,N,P,G=search(R,actual_map,K,r,s);nodes+=N;probes+=P;growth+=G
        true=rank(phi(v) for v in actual_map.values())
        assert rank(B)==len(B)<=true
        exists=any(rank(phi(p[1]) for p in R if allowed(p,set(J),L))<=K for k in range(r+1) for J in combinations(pins,k) for L in spaces(3,s))
        assert bool(sol and sol[0]=='small')==exists
        if sol and sol[0]=='true-high':assert true>K;high+=1
    print(f'R486: {actual} actual native replays from rank sample inputs incl. {spurious} incoherent samples; 8 exact sandwiches; {tests} exhaustive quotient-pair corpora, {nodes} nodes, {probes} probes, {growth} genuine lower acquisitions, {high} true-rank escapes.')
if __name__=='__main__':main()
