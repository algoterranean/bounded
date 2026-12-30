"""Actual Boolean clause module tensor vs exhaustive raw conjunction."""
import random,itertools
def bits(n):
    return itertools.product((0,1),repeat=n)
def valid(clauses,a):
    return all(any(bool(a[abs(x)-1]) == (x>0) for x in c) for c in clauses)
def profile(clauses,k,q):
    return {b: next((w for w in bits(q) if valid(clauses,b+w)),None)
            for b in bits(k)}
def rename(clauses, boundary, private):
    idx=boundary+private
    return [[(1 if l>0 else -1)*idx[abs(l)-1] for l in cl] for cl in clauses]
rng=random.Random(1615)
tested=positive=negative=rows=0
for _ in range(800):
    h=rng.randrange(4)
    num=rng.randrange(1,5)
    raw=[]; modules=[]; plen=h
    for j in range(num):
        k=rng.randrange(h+1)
        q=rng.randrange(3)
        boundary=rng.sample(list(range(1,h+1)),k)
        private=list(range(plen+1,plen+q+1))
        plen+=q
        r=k+q
        clauses=[[rng.choice((-1,1))*rng.randrange(1,r+1)
                   for _ in range(rng.randrange(1,4))]
                 for _ in range(rng.randrange(5))] if r else ([[]] if rng.randrange(4)==0 else [])
        table=profile(clauses,k,q)
        raw+=rename(clauses,boundary,private)
        modules.append((table,boundary,private))
    total=0; stitched=None
    for b in bits(h):
        local=[table[tuple(b[i-1] for i in boundary)] for table,boundary,pr in modules]
        support=all(w is not None for w in local)
        truth=any(valid(raw,b+w) for w in bits(plen-h))
        assert support==truth
        rows+=1
        if support:
            stitched=list(b)+[0]*(plen-h)
            for w,(_,_,private) in zip(local,modules):
                for i,v in zip(private,w): stitched[i-1]=v
            assert valid(raw,stitched)
            total+=1
    assert bool(total)==any(valid(raw,a) for a in bits(plen))
    if stitched is not None:
        positive+=1
    else: negative+=1
    tested+=1
print(f"{tested} raw module conjunctions; {rows} boundary rows exactly checked; {positive} satisfiable, {negative} unsatisfiable; all stitched witnesses actual.")
