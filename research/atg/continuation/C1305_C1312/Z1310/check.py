"""Toy fixed-block sweep: compare local neighbor update with direct virtual Step;
compare pure physical-position schedule for data-varying ticks. Not native serializer."""
import random
rng=random.Random(1310)
def update_old(cells, h, writes, moves, n):
    B=len(cells)
    result=[row[:] for row in cells]
    for k,head in enumerate(h):
        if k: result[head][k]=writes[k]
    heads=[min(n+1,max(0,h[0]+moves[0]))]+[max(0,h[k]+moves[k]) for k in range(1,len(h))]
    assert all(0<=head<B for head in heads)
    flags=[[j==head for head in heads] for j in range(B)]
    return result, flags

def local_sweep(cells, flags, writes, moves, n):
    B=len(cells); K=len(writes); new=[]; newflags=[]
    trace=[]  # fixed local read addresses + sequential write destinations, independent of actual data
    for j in range(B):
        # guard blocks conceptual at -1 and B; native implementation allocates them
        neighbors=[k for k in (j-1,j,j+1)]
        trace.extend((r,j) for r in neighbors)
        c=[]; f=[]
        for k in range(K):
            here=flags[j][k]
            c.append(writes[k] if k and here else cells[j][k])
            def deliver(source):
                if not (0<=source<B and flags[source][k]): return False
                target=max(0,source+moves[k])
                if k==0: target=min(n+1,target)
                return target==j
            f.append(any(deliver(src) for src in neighbors))
        new.append(c); newflags.append(f)
    return new,newflags,trace

checks=0
for B in range(4,35):
    n=B-3
    expected=[(r,j) for j in range(B) for r in (j-1,j,j+1)]
    for _ in range(100):
        K=6
        cells=[[rng.randrange(3) for k in range(K)] for j in range(B)]
        h=[rng.randrange(n+2)]+[rng.randrange(B-1) for k in range(1,K)]
        flags=[[j==head for head in h] for j in range(B)]
        writes=[rng.randrange(3) for k in range(K)]
        moves=[rng.choice([-1,0,1]) for k in range(K)]
        direct=update_old(cells,h,writes,moves,n)
        sweeps=local_sweep(cells,flags,writes,moves,n)
        assert direct==sweeps[:2]
        assert sweeps[2]==expected
        checks+=1
print("virtual local update and fixed address schedule",checks)
