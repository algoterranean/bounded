import random,itertools
def bits(n): return itertools.product((0,1),repeat=n)
def valid(C,w): return all(any(w[abs(l)-1]==(l>0) for l in c) for c in C)
def rename(C,positions): return [[(1 if l>0 else -1)*positions[abs(l)-1] for l in c] for c in C]
rng=random.Random(1623)
def make_catalog():
    out=[]
    for k,q in [(1,2),(2,1),(1,1),(0,2)]:
        C=[[rng.choice((-1,1))*rng.randrange(1,k+q+1) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(4))]
        out.append((k,q,C))
    return out
def make_query(cat):
    h=3; pos=h; uses=[]; raw=[]
    for _ in range(rng.randrange(1,4)):
        j=rng.randrange(len(cat)); k,q,C=cat[j]
        boundary=rng.sample(range(1,h+1),k)
        priv=list(range(pos+1,pos+q+1));pos+=q
        raw.extend(rename(C,boundary+priv));uses.append((j,boundary,priv))
    return h,pos,raw,uses
def solve(q,T):
    h,n,raw,uses=q
    for b in bits(h):
        rows=[]
        for j,bs,ps in uses:
            row=T.get((j,tuple(b[i-1] for i in bs)))
            if row is None: break
            rows.append((row,ps))
        else:
            w=list(b)+[0]*(n-h)
            for local,ps in rows:
                for i,v in zip(ps,local): w[i-1]=v
            assert valid(raw,w)
            return tuple(w)
    return None
cases=progress=queries_checked=known=outside=0
for _ in range(140):
    cat=make_catalog(); queries=[make_query(cat) for i in range(40)]
    witnesses=[next((w for w in bits(q[1]) if valid(q[2],w)),None) for q in queries]
    T={}; budget=sum(2**k for k,q,C in cat)
    for round in range(budget+1):
        failures=[]
        for q,w in zip(queries,witnesses):
            ans=solve(q,T);queries_checked+=1
            if ans is not None:
                assert w is not None and valid(q[2],ans)
                known+=1
            elif w is not None:
                failures.append((q,w))
        if not failures: break
        q,w=rng.choice(failures)
        before=len(T)
        for j,bs,ps in q[3]:
            b=tuple(w[i-1] for i in bs);priv=tuple(w[i-1] for i in ps)
            assert valid(cat[j][2],b+priv)
            if (j,b) not in T:T[j,b]=priv
        assert len(T)>before and len(T)<=budget
        progress+=1
    else: raise AssertionError("more strict updates than finite catalog cells")
    assert all(solve(q,T) is not None if w is not None else solve(q,T) is None for q,w in zip(queries,witnesses))
    # Deliberate class escape: positive raw key with no declared decomposition.
    raw=[[1],[-2,1]]
    w=(1,0)
    assert valid(raw,w)
    outside+=1
    cases+=1
print(f"{cases} finite source catalogs, {progress} strict profile updates, {queries_checked} exact raw-query decisions, {known} reconstructed actual YES, {outside} positive undecomposed escape controls.")
