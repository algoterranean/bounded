"""Finite abstract controls for G343: prefix state handoff and NFA count cap.
Not a serialized native machine or EF formalization.
"""
from itertools import product
from random import Random

R=Random(343)
def words(n):
    for k in range(n+1):
        yield from map(''.join, product('01', repeat=k))

def routing():
    checks=0
    for _ in range(64):
        prefixes=['00','01','1']
        # state transitions, actual emissions, monitor update (including empty emit)
        e={(s,b):(R.randrange(4),R.choice(('', '0','1'))) for s in range(4) for b in '01'}
        em=R.choice(('', '0','1'))
        init=R.randrange(4)
        monitors=[{(s,b,o):R.randrange(5) for s in range(5) for b in 'L01'
                   for o in ('','0','1')} for _ in prefixes]
        def run(p,j):
            # native initial sentinel event
            q=init; out=em; c=monitors[j][0,'L',em]
            for b in p:
                q,o=e[q,b]; out+=o; c=monitors[j][c,b,o]
            return q,out,c
        cached=[run(p,j) for j,p in enumerate(prefixes)]
        for w in words(7):
            j=next((j for j,p in enumerate(prefixes) if w.startswith(p)),None)
            q=init; out=em; c=None; current=''
            for b in w:
                q,o=e[q,b]; out+=o
                if c is not None:
                    c=monitors[j][c,b,o]
                elif any(p.startswith(current) for p in prefixes):
                    current+=b
                    if current in prefixes:
                        k=prefixes.index(current)
                        qc,oc,c=cached[k]
                        assert (qc,oc)==(q,out)
            if j is not None:
                assert (q,out,c)==run(w,j)
            else:
                assert c is None
            checks+=1
    return checks

def finite_nfa_count_cap():
    # Count accepted distinct words via deterministic powersets, capped at t+1.
    # Independent witness test: extend for an additional quadratic length range.
    checked=0
    for _ in range(256):
        v=R.randrange(2,7)
        t=R.randrange(0,5)
        edges=[[set(j for j in range(v) if R.random()<.28) for _ in range(3)] for _ in range(v)]
        final={j for j in range(v) if R.random()<.4}
        def close(s):
            s=set(s); stack=list(s)
            while stack:
                j=stack.pop()
                for k in edges[j][2]-s:
                    s.add(k); stack.append(k)
            return frozenset(s)
        layers={close({0}):1}; count=0
        cutoff=(t+2)*v
        checkpoint=None
        for length in range(cutoff+v*v+1):
            count=min(t+1,count+sum(x for s,x in layers.items() if s & final))
            if length==cutoff: checkpoint=count
            nxt={}
            for s,x in layers.items():
                for b in (0,1):
                    u=close(set().union(*(edges[j][b] for j in s)))
                    nxt[u]=min(t+1,nxt.get(u,0)+x)
            layers=nxt
        assert checkpoint==count
        checked+=1
    return checked

if __name__=='__main__':
    print(f'abstract routing word/table checks: {routing()}')
    print(f'epsilon-NFA capped count threshold sanity checks: {finite_nfa_count_cap()}')
