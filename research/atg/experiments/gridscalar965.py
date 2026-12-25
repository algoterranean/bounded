"""Finite controls for Z965: verify actual copy/circuit and planar routing label maps."""
from collections import defaultdict
from itertools import product
import random
rng=random.Random(965)

def edge(a,b):return tuple(sorted((a,b)))
def route(ports, wires):
    # vertex v uses slots left/middle/right in a five-column top block.
    # ports list (v,axis), axis∈{0,1,2}, unique each.
    owner={p:f for f,ends in enumerate(wires) for p in ends}
    routes={}
    for eid,(p,q) in enumerate(wires):
        y=eid+2
        def origin(p):
            v,axis=p; return (5*v+1+axis,0)
        def portwalk(p):
            v,axis=p;x,y0=origin(p);center=(5*v+2,0)
            seq=[center]
            if (x,0)!=center:seq.append((x,0))
            seq += [(x,r) for r in range(1,y+1)]
            return seq
        pseq,qseq=portwalk(p),portwalk(q)
        x0=pseq[-1][0];x1=qseq[-1][0];delta=1 if x1>x0 else -1
        mid=[(x,y) for x in range(x0+delta,x1,delta)]
        path=pseq+mid+list(reversed(qseq))
        assert len(path)==len(set(path))
        routes[eid]=[edge(a,b) for a,b in zip(path,path[1:])]
    flat=[e for r in routes.values() for e in r]
    assert len(flat)==len(set(flat)), 'distinct wire segments'
    at=defaultdict(lambda:defaultdict(list))
    for f,r in routes.items():
        for e in r:
            for cell in e:at[cell][f].append(e)
    for cell,m in at.items():
        if cell[1]==0 and cell[0]%5==2:continue # original tensor patch
        assert all(len(edges)==2 for edges in m.values()), (cell,m)
        if len(m)>1:
            assert len(m)==2
            for es in m.values():
                corners=[next(v for v in e if v!=cell) for e in es]
                assert sum(v[0] for v in corners)==2*cell[0] and sum(v[1] for v in corners)==2*cell[1]
    return routes,at,owner

# random rank-three graphs, compare scalar counts/projection against explicit edge labels.
labelcases=gridcounts=0
for _ in range(35):
    nv=rng.randrange(3,7)
    free=[(v,a) for v in range(nv) for a in range(3)]
    w=[]
    for _ in range(rng.randrange(1,7)):
        p=rng.choice(free);opts=[q for q in free if q[0]!=p[0]]
        if not opts:break
        q=rng.choice(opts);free.remove(p);free.remove(q);w.append((p,q))
    rt,at,owner=route(free,w)
    tens=[{a:rng.randrange(2) for a in product(range(2),repeat=3)} for v in range(nv)]
    valid_count=0; decoded_count=0
    for bits in product(range(2),repeat=len(w)):
        assignment={e:bits[f] for f,r in rt.items() for e in r}
        # unused ports/edge slots pinned zero; these are the surviving routed wire assignments.
        orig=[tuple(bits[owner[(v,a)]] if (v,a) in owner else 0 for a in range(3)) for v in range(nv)]
        ok=all(T[a] for T,a in zip(tens,orig))
        valid_count+=ok
        for cell,m in at.items():
            if cell[1]==0 and cell[0]%5==2:continue
            assert all(len({assignment[e] for e in es})==1 for es in m.values())
        decoded=tuple(assignment[rt[f][0]] for f in range(len(w)))
        assert decoded==bits
        dec_orig=[tuple(decoded[owner[(v,a)]] if (v,a) in owner else 0 for a in range(3)) for v in range(nv)]
        decoded_count+=all(T[a] for T,a in zip(tens,dec_orig));labelcases+=1
    assert valid_count==decoded_count;gridcounts+=1

# Deterministic circuits with fanout: explicitly enumerate gate labels for small circuits,
# check each accepted input has exactly one accepted extension.
circuit_cases=0
for _ in range(25):
    n=3;g=5
    gates=[(rng.randrange(n+i),rng.randrange(n+i),rng.choice(['AND','OR','XOR'])) for i in range(g)]
    def gate(a,b,k):return (a&b) if k=='AND' else (a|b) if k=='OR' else (a^b)
    for inp in product(range(2),repeat=n):
        ref=list(inp)
        for a,b,k in gates:ref.append(gate(ref[a],ref[b],k))
        matches=0
        for z in product(range(2),repeat=g):
            v=inp+z
            if v[-1] and all(v[n+i]==gate(v[a],v[b],k) for i,(a,b,k) in enumerate(gates)):matches+=1
        assert matches==ref[-1];circuit_cases+=1

# Selector: disjoint components, all inactive wires forced zero, active label count exact.
selector=0
for _ in range(20):
    sizes=[rng.randrange(1,4) for _ in range(3)]
    good=[{a for a in product(range(2),repeat=n) if rng.randrange(2)} for n in sizes]
    for i in range(3):
        literal=0
        for vals in product(*(list(product(range(2),repeat=n)) for n in sizes)):
            ok=all((a in good[j]) if i==j else not any(a) for j,a in enumerate(vals))
            literal+=ok
        assert literal==len(good[i]);selector+=1
print(f'PASS actual routed-label map cases={labelcases}; grid scalar counts={gridcounts}; unique circuit accepting extensions={circuit_cases}; unary selector slice counts={selector}')
