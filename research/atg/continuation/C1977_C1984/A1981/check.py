from pathlib import Path
import importlib.util,sys,itertools,random
from functools import lru_cache
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1981);parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(tuple(sorted(c)) for c in C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def bits(i,k):return tuple((i>>(k-1-j))&1 for j in range(k))
def mask(c):return sum(1<<x for x in {2*i+(b==1) for i,b in c})
def mono(c):return {mask(c)}
def mul(a,m):
    o=set()
    for z in a:
        p=z|m
        if p in o:o.remove(p)
        else:o.add(p)
    return o
def taut(c):return any((i,1-b) in c for i,b in c)
def graph(cs):
    g={}
    for C in cs:
        v={i for i,b in C}
        for x in v:g.setdefault(x,set()).update(v-{x})
    return g

def dp(F,order,cap):
    initial=[frozenset(c) for c in parse(F)];nodes=[];cur={}
    for k,c in enumerate(initial):
        if taut(c) or c in cur:continue
        cur[c]=len(nodes);nodes.append((c,'ax',k))
    g=graph(cur);maxw=0;pairs=0
    for x in order:
        if x not in g:raise ValueError('unallocated elimination index')
        neighbors=g.pop(x);maxw=max(maxw,len(neighbors))
        if len(neighbors)>cap:raise ValueError('width')
        for a in neighbors:g[a].discard(x);g[a].update(neighbors-{a})
        pos=[c for c in cur if (x,1) in c];neg=[c for c in cur if (x,0) in c]
        keep={c:j for c,j in cur.items() if (x,1) not in c and (x,0) not in c}
        assert len(pos)<=3**len(neighbors) and len(neg)<=3**len(neighbors)
        for c,d in itertools.product(pos,neg):
            assert {i for i,b in c|d}-{x}<=neighbors
            pairs+=1;r=(c-{(x,1)})|(d-{(x,0)})
            if taut(r) or r in keep:continue
            keep[r]=len(nodes);nodes.append((r,'res',(cur[c],cur[d],x)))
        cur=keep
    return cur,nodes,maxw,pairs

def verify(F,nodes):
    initial=parse(F);prev=[];lines=0
    for C,op,a in nodes:
        if op=='ax':
            if C!=frozenset(initial[a]):return False,lines
            lines+=1
        else:
            i,j,x=a
            if i>=len(prev) or j>=len(prev):return False,lines
            P,Q=prev[i],prev[j]
            if (x,1) not in P or (x,0) not in Q:return False,lines
            c=P-{(x,1)};d=Q-{(x,0)}
            if c|d!=C:return False,lines
            u=mul(mono(P),mask(d));v=mul(mono(Q),mask(c))
            comp={0,1<<(2*x),1<<(2*x+1)}
            rel=mul(comp,mask(C))
            if u^v^rel!=mono(C):return False,lines
            lines+=6
        prev.append(C)
    return True,lines

fixtures=prooflines=pairs=reject=projection=ordinary=core=0
for _ in range(75):
    n=4;C=[((i,0),(i,1)) for i in range(n)]
    C += [tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(2,9))]
    F=make(C)
    # eliminate all actually occurring non-taut names; width <=3.
    order=list(graph([frozenset(c) for c in parse(F) if not taut(c)]))
    rng.shuffle(order)
    cur,nodes,w,p=dp(F,order,3);ok,L=verify(F,nodes);assert ok
    actual=[z for z in A(n) if val(F,z)]
    assert (frozenset() not in cur)==bool(actual)
    for z in actual:assert all(any(z[i]==b for i,b in c) for c in cur);projection+=1
    if not actual:ordinary+=1
    if nodes and any(op=='res' for _,op,_ in nodes):
        bad=list(nodes);i=next(i for i,(_,op,_) in enumerate(bad) if op=='res')
        c,op,(a,b,x)=bad[i];bad[i]=(c,op,(a,b,x+20))
        assert not verify(F,bad)[0];reject+=1
    fixtures+=1;prooflines+=L;pairs+=p
# Thin private gadgets around arbitrarily wide retained core.
for ncore in [8,12,24,40]:
 for _ in range(10):
    secret=tuple(rng.randrange(2) for _ in range(3))
    G=make(tuple(tuple((i,1-b) for i,b in enumerate(z)) for z in A(3) if z!=secret))
    clauses=[];order=[]
    for j,c in enumerate(parse(G)):
        a=ncore+j;order.append(a)
        clauses.extend([c+((a,0),),c+((a,1),)])
    # Retained wide clause creates a clique on unused core extras, not eliminated.
    clauses.append(tuple((i,1) for i in range(ncore)))
    F=make(clauses);cur,nodes,w,p=dp(F,order,3)
    assert w==3 and set(map(frozenset,parse(G)))<=set(cur)
    ok,L=verify(F,nodes);assert ok
    for _ in range(8):
        z=secret+(1,)+(0,)*(ncore-4)+tuple(rng.randrange(2) for a in order)
        assert val(F,z) and val(G,z[:3]);assert all(any(z[i]==b for i,b in c) for c in cur)
        projection+=1
    try:dp(F,order,2)
    except ValueError:reject+=1
    else:raise AssertionError('invalid claimed width')
    core+=1;prooflines+=L;pairs+=p
print(f'{fixtures} actual arbitrary raw DP fixtures, {ordinary} genuine empty residual refutations, {core} recovered sealed-core fixtures (retained width up to40, eliminated width3)')
print(f'{pairs} actual opposing resolution pairs, {prooflines} exact sparse PC lines, {projection} raw/residual/core witness checks, {reject} invalid width/pivot rejects')
print('Toy sealed roots and explicit graph/proof checks, not cryptographic security or native machine history.')
