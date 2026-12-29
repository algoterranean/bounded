import random, hashlib
rng=random.Random(1777)

def scc_topo(edges,n):
    reach=[{i} for i in range(n)]
    for a,b in edges: reach[a].add(b)
    for k in range(n):
        for i in range(n):
            if k in reach[i]: reach[i]|=reach[k]
    groups=[]; seen=set()
    for i in range(n):
        if i not in seen:
            g={j for j in reach[i] if i in reach[j]};groups.append(g);seen|=g
    c={j:i for i,g in enumerate(groups) for j in g}
    dep={(c[a],c[b]) for a,b in edges if c[a]!=c[b]}
    order=[]
    while len(order)<len(groups):
        nxt=next(i for i in range(len(groups)) if i not in order and all(b!=i or a in order for a,b in dep))
        order.append(nxt)
    desc={i:{c[j] for a in groups[i] for j in reach[a]}-{i} for i in range(len(groups))}
    return groups,c,order,desc

# Actual small CNF raw fixture: signed unit x1 of chosen polarity; append
# raw-dependent inert clauses and optionally contradictory opposite unit.
# Every generated positive witness is explicitly checked against all clauses.
def raw_of(p,rawpred,slots,j):
    data=b''.join(repr(slots[i]).encode() for i in rawpred[j])+p+bytes([j])
    h=hashlib.sha256(data).digest()
    v=1 if h[0]&1 else -1
    clauses=[(v,), (2,-2), (3,-3)]
    if h[1]%4==0: clauses.append((-v,))
    # Actual literal framing changes with predecessor-dependent digest bits.
    for i in range(4,12): clauses.append((i,-i) if h[i]&1 else (-i,i))
    return tuple(clauses)
def val(F,w):
    return all(any((w[abs(l)-1] if l>0 else not w[abs(l)-1]) for l in c) for c in F)
def witness(F,recipe_support,slots,j):
    h=hashlib.sha256(repr([slots[i] for i in recipe_support[j]]).encode()).digest()
    w=[bool(h[i%len(h)]&1) for i in range(11)]
    w[0]=F[0][0]>0
    return tuple(w)

runs=repairs=changes=valid=noncechecks=0
for _ in range(2500):
    n=rng.randrange(1,11)
    rawpred=[[i for i in range(j) if rng.randrange(5)==0] for j in range(n)]
    recpred=[list(set(rawpred[j]+[i for i in range(n) if rng.randrange(7)==0])) for j in range(n)]
    edges={(a,j) for j in range(n) for a in set(rawpred[j]+recpred[j])}
    groups,c,ordc,desc=scc_topo(edges,n)
    order=[j for comp in ordc for j in sorted(groups[comp])]
    pos={j:i for i,j in enumerate(order)}
    assert all(pos[a]<pos[j] for j in range(n) for a in rawpred[j])
    # Nondescendant replay closure (include transitive component reachability).
    for comp in ordc:
        excluded=desc[comp]|{comp}
        assert all(c[a] not in excluded for a,b in edges if c[b] not in excluded)
    p=rng.randbytes(12);slots={};hist={};serial=0
    def fill():
        global serial,changes
        for j in order:
            if j not in slots:
                F=raw_of(p,rawpred,slots,j)
                if j in hist and hist[j]!=F: changes+=1
                hist[j]=F
                serial+=1
                L=19+11 # exact 11-bit fixture witness bound, fixed local security slack
                slots[j]=(F,'N',rng.getrandbits(L),L,serial)
    fill();previous=0;localsteps=0
    while True:
        conflicts=[]
        for j in order:
            F,status,*rest=slots[j]
            assert F==raw_of(p,rawpred,slots,j)
            if status=='P': assert val(F,rest[0]);valid+=1
            else:
                w=witness(F,recpred,slots,j)
                if val(F,w): conflicts.append((j,w))
        if not conflicts:break
        j,w=rng.choice(conflicts);F=slots[j][0];comp=c[j]
        erase={h for h in order if (c[h]==comp and pos[h]>pos[j]) or c[h] in desc[comp]}
        for h in erase|{j}:
            old=slots[h]
            if old[1]=='N' and c[h]==comp: assert len(w)+19<=old[3];noncechecks+=1
        slots[j]=(F,'P',w)
        for h in erase:slots.pop(h)
        fill()
        bits=sum((slots[h][1]=='P')<<(n-1-pos[h]) for h in order)
        assert bits>previous;previous=bits
        localsteps+=1;repairs+=1
        assert localsteps<2**n
    runs+=1
print(f'{runs} component simulations; {repairs} lex repairs; {changes} moving raw-name changes; {valid} genuine positive CNF checks; {noncechecks} local nonce margin controls')
