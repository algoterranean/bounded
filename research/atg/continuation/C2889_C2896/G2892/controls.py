"""Independent exact arbitrary-prefix parity fibres and bridge/nonbridge checks."""
from pathlib import Path
import sys,itertools,collections,random
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2009_C2016/G2012')]
import outer as V
def raw(cs):return V.mark(V.N.encode_formula(tuple(tuple((abs(l)-1,int(l>0)) for l in c) for c in cs)))
def graph(n,E):
    adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E):adj[a].append(i);adj[b].append(i)
    return adj
def components(n,E,remain):
    A=graph(n,[E[i] for i in remain]); # independent connected search with original IDs
    seen=set();groups=[]
    for v in range(n):
        if v in seen:continue
        G={v};stack=[v];seen.add(v)
        for a in stack:
            for i in remain:
                u,w=E[i]
                if a in (u,w):
                    z=w if a==u else u
                    if z not in G:G.add(z);seen.add(z);stack.append(z)
        groups.append(G)
    return groups
def weights(n,E,adj,c,prefix,q):
    W=[]
    for v,scope in enumerate(adj):
        F=[e for e in scope if e in prefix];pair=[]
        for b in (0,1):
            x=1
            for a in itertools.product((0,1),repeat=len(F)):
                if (sum(a)+b)%2==c[v]:continue
                f=1
                for e,t in zip(F,a):f=f*(prefix[e] if t else 1-prefix[e])%q
                x=x*(1-f)%q
            pair.append(x)
        W.append(tuple(pair))
    return W
def formula(adj,c):
    return [tuple(-e-1 if b else e+1 for e,b in zip(scope,bits))
        for v,scope in enumerate(adj)
        for bits in itertools.product((0,1),repeat=len(scope))
        if sum(bits)%2!=c[v]]
def arith(cs,x,q):
    z=1
    for c in cs:
        f=1
        for l in c:f=f*(1-x[l-1] if l>0 else x[-l-1])%q
        z=z*(1-f)%q
    return z
def phase(W,G,q):
    P=M=1
    for v in G:
        a,b=W[v];P=P*(a+b)%q;M=M*(a-b)%q
    h=pow(2,-1,q)
    return (h*(P+M)%q,h*(P-M)%q)
def contraction(n,E,remain,W,q):
    G=components(n,E,remain); exp=len(remain)-n+len(G);assert exp>=0
    z=pow(2,exp,q)
    for C in G:z=z*phase(W,C,q)[0]%q
    return z
def parity_vec(n,E,remain,x):
    p=[0]*n
    for i,b in zip(remain,x):
        u,v=E[i];p[u]^=b;p[v]^=b
    return tuple(p)
fixtures=[
 (6,[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(2,3)]), # actual bridge
 (4,[(0,1),(0,1),(1,2),(2,3),(3,0)]), # parallel
 (5,[(0,1),(1,2),(2,0),(3,4)]), # disconnected
 (6,[(i,j) for i in range(3) for j in range(3,6)]), # cubic
]
rng=random.Random(2892);local=profilechecks=br=nb=rawchecks=phasechecks=0
for n,E in fixtures:
    adj=graph(n,E);c=[1]+[0]*(n-1);cs=formula(adj,c)
    assert all(len(s)<=3 for s in adj)
    # genuine native raw unsat and literal arith Boolean exact
    for x in itertools.product((0,1),repeat=len(E)):
        assert not V.val(raw(cs),V.mark(x))
        assert arith(cs,x,17)==0
        rawchecks+=1
    # Every arbitrary subset of residual edges, exact fibre counts including isolated vertices.
    for mask in range(1<<len(E)):
        remain=[i for i in range(len(E)) if mask>>i&1]
        G=components(n,E,remain)
        freq=collections.Counter(parity_vec(n,E,remain,x) for x in itertools.product((0,1),repeat=len(remain)))
        h=2**(len(remain)-n+len(G))
        for a in itertools.product((0,1),repeat=n):
            assert freq[a]==(h if all(sum(a[v] for v in C)%2==0 for C in G) else 0)
            profilechecks+=1
        # Explicit per-component spanning tree flow: for each possible even profile,
        # choose arbitrary chord values and solve tree via leaf removal.
        for q in (3,5,17):
            fixed={i:rng.randrange(q) for i in range(len(E)) if i not in remain}
            W=weights(n,E,adj,c,fixed,q)
            total=0
            for bits in itertools.product((0,1),repeat=len(remain)):
                a=[fixed.get(i,0) for i in range(len(E))]
                for i,b in zip(remain,bits):a[i]=b
                p=parity_vec(n,E,remain,bits)
                wt=1
                for v in range(n):wt=wt*W[v][p[v]]%q
                assert wt==arith(cs,a,q)
                total=(total+wt)%q;local+=1
            assert total==contraction(n,E,remain,W,q)
            # Try every possible next edge deletion, not a favored order.
            for i in remain:
                rest=[j for j in remain if j!=i];gg=components(n,E,rest)
                W0=weights(n,E,adj,c,{**fixed,i:0},q)
                W1=weights(n,E,adj,c,{**fixed,i:1},q)
                for v in range(n):
                    assert W0[v]==W[v]
                    assert W1[v]==(W[v][::-1] if v in E[i] else W[v])
                S0=contraction(n,E,rest,W0,q);S1=contraction(n,E,rest,W1,q)
                assert (S0+S1)%q==total
                if len(gg)==len(G):
                    assert S0==S1 and S0*2%q==total
                    nb+=1
                else:
                    A,B=(next(g for g in gg if u in g) for u in E[i])
                    assert A!=B
                    old=next(g for g in G if E[i][0] in g)
                    ea,oa=phase(W,A,q);eb,ob=phase(W,B,q)
                    assert (ea*eb+oa*ob)%q==phase(W,old,q)[0]
                    br+=1
                phasechecks+=1
print('independent fixtures',len(fixtures),'raw Boolean Val',rawchecks,'incidence profile checks',profilechecks)
print('arbitrary-prefix local product checks',local,'nonbridge recurrence',nb,'bridge recurrence',br,'total phase checks',phasechecks)
# Independent constructive spanning-forest fibre solver, not just counting.
construct=0
for n,E in fixtures:
    for mask in range(1<<len(E)):
        remain=[i for i in range(len(E)) if mask>>i&1]
        comp=list(range(n));tree=[];chords=[]
        for i in remain:
            u,v=E[i];a,b=comp[u],comp[v]
            if a==b:chords.append(i)
            else:
                tree.append(i);comp=[a if t==b else t for t in comp]
        groups=components(n,E,remain)
        assert len(chords)==len(remain)-n+len(groups)
        generated=set()
        for a in itertools.product((0,1),repeat=n):
            if not all(sum(a[v] for v in C)%2==0 for C in groups):continue
            for bits in itertools.product((0,1),repeat=len(chords)):
                f=dict(zip(chords,bits));need=list(a);edges=set(tree)
                for i,b in f.items():u,v=E[i];need[u]^=b;need[v]^=b
                while edges:
                    incidence=collections.defaultdict(list)
                    for i in edges:
                        u,v=E[i];incidence[u].append(i);incidence[v].append(i)
                    v=next(v for v,es in incidence.items() if len(es)==1)
                    i=incidence[v][0];u=E[i][1] if E[i][0]==v else E[i][0]
                    bit=need[v];f[i]=bit;need[v]^=bit;need[u]^=bit;edges.remove(i)
                assert not any(need)
                x=tuple(f[i] for i in remain);assert parity_vec(n,E,remain,x)==a
                assert x not in generated;generated.add(x);construct+=1
        assert len(generated)==2**len(remain)
print('constructive spanning-forest unique extensions',construct)
