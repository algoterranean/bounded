"""Independent E5 switch-and-address replay, CPython 3.12."""
from itertools import groupby
from random import Random

def walk(rng, steps, n):
    pos=a=b=0
    for t in range(steps):
        yield pos, (a,b), (rng.randrange(3),rng.randrange(3))
        pos=max(0,min(n+1,pos+rng.randrange(-1,2)))
        a=max(0,a+rng.randrange(-1,2))
        b=max(0,b+rng.randrange(-1,2))

def audit(trace,cut):
    span=versions=0
    visits={}
    for pos,head,write in trace:
        for j,key in enumerate(head):
            visits.setdefault((j,key),[]).append((pos>cut,write[j]))
    for seq in visits.values():
        span+=sum(p[0]!=q[0] for p,q in zip(seq,seq[1:]))
        value=0
        sides=set()
        for side,w in seq:
            if sides:
                sides.add(side)
            if w!=value:
                versions+=len(sides)==2
                sides={side}
                value=w
        versions+=len(sides)==2

    owner={}
    dirty=[set(),set()]
    last=[{},{}]
    changed=[{},{}]
    tape={}
    fetches=syncs=switches=0
    for side,rows in groupby(trace,key=lambda r:int(r[0]>cut)):
        rows=list(rows)
        other=1-side
        switches+=1
        start=rows[0][1]
        # Last-visit lists are computable by both sides from public ownership.
        queues={}
        # Last-change lists are private to the passive party. Only the first
        # address or an absent marker is announced on each ray.
        private={}
        front={}
        for j,h in enumerate(start):
            for ray in (-1,0,1):
                queues[j,ray]=sorted((x for (k,x),o in owner.items() if k==j and o==other
                                     and (x>h)-(x<h)==ray),reverse=ray>0)
            for ray in (-1,1):
                private[j,ray]=sorted((x for k,x in dirty[other] if k==j
                                     and (1 if x>=h else -1)==ray),reverse=ray>0)
                front[j,ray]=private[j,ray].pop() if private[j,ray] else None
        touched=set()
        for _,heads,writes in rows:
            for j,(x,w) in enumerate(zip(heads,writes)):
                key=j,x
                h=start[j]
                ray=(x>h)-(x<h)
                if key not in touched and owner.get(key)==other:
                    # Only tape and ray communicated, passive party infers x.
                    assert queues[j,ray].pop()==x
                    last[side][key]=last[other][key]
                    fetches+=1
                ray=ray or 1
                if front[j,ray]==x:
                    dirty[other].remove(key)
                    changed[side][key]=changed[other][key]
                    front[j,ray]=private[j,ray].pop() if private[j,ray] else None
                    syncs+=1
                old=tape.get(key,0)
                assert key not in dirty[other]
                assert changed[side].get(key,0)==last[side].get(key,0)==old
                if old!=w:
                    dirty[side].add(key)
                tape[key]=last[side][key]=changed[side][key]=w
                touched.add(key)
        for j in range(2):
            data=[x for k,x in touched if k==j]
            # Only endpoints are transmitted.
            assert len(data)==max(data)-min(data)+1
            for x in range(min(data),max(data)+1):
                owner[j,x]=side
    assert (fetches,syncs)==(span,versions)
    return switches-1,fetches,syncs

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    seed=174729
    rng=Random(seed)
    tests=[]
    for _ in range(150):
        tr=list(walk(rng,220,12))
        for u in range(1,12):
            tests.append(audit(tr,u))
    print(seed,len(tests),*(sum(col) for col in zip(*tests)))
