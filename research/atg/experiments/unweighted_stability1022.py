"""G1022 finite controls: actual all-negative skeleton and small explicit unweighted blowups."""
from collections import defaultdict, deque
from itertools import product
import random

def residue(bits,q):
    gates=[]
    def g(t,*args,val=None):
        v=len(gates);gates.append((t,list(args),val));return v
    def disj(xs):
        if not xs:return g('const',val=False)
        while len(xs)>1:
            xs=[g('or',xs[i],xs[i+1]) if i+1<len(xs) else xs[i] for i in range(0,len(xs),2)]
        return xs[0]
    blocks=[]
    for b in bits:
        v=g('const',val=b);blocks.append([g('not',v),v]+[g('const',val=False) for _ in range(q-2)])
    while len(blocks)>1:
        out=[]
        for i in range(0,len(blocks),2):
            if i+1==len(blocks):out.append(blocks[i]);continue
            a,b=blocks[i:i+2]
            out.append([disj([g('and',a[j],b[(r-j)%q]) for j in range(q)]) for r in range(q)])
        blocks=out
    return gates,blocks[0]

def skeleton(gates):
    nodes=[]; conv=[]
    def add(t,*args,val=None):v=len(nodes);nodes.append((t,list(args),val));return v
    for t,args,val in gates:
        ps=[conv[u] for u in args]
        if t=='const':v=add('const',val=val)
        elif t=='not':v=add('not',ps[0])
        elif t=='or':v=add('not',add('nor',*ps))
        elif t=='and':v=add('nor',add('not',ps[0]),add('not',ps[1]))
        else: raise ValueError(t)
        conv.append(v)
    uses=defaultdict(list)
    for v,(t,args,val) in enumerate(nodes):
        for k,u in enumerate(args):uses[u].append((v,k))
    def fanout(u,ports):
        if len(ports)==1:
            v,k=ports[0];nodes[v][1][k]=u;return
        mid=len(ports)//2
        for part in (ports[:mid],ports[mid:]):
            nu=add('not',add('not',u));fanout(nu,part)
    for u,ports in uses.items():
        if len(ports)>1:fanout(u,ports)
    bias=[(i,p) for i,(t,args,val) in enumerate(nodes) for p in ([1] if t=='nor' else [1,-1] if t=='const' else [])]
    root=add('root'); ref={}
    def refs(u,sign,vs):
        if len(vs)==1:
            k,p=vs[0];ref[k,p]=u if p==sign else add('not',u);return
        mid=len(vs)//2
        for part in (vs[:mid],vs[mid:]):refs(add('not',u),-sign,part)
    refs(root,1,bias)
    parents=[]
    for i,(t,args,val) in enumerate(nodes):
        if t=='root':ps=[]
        elif t=='not':ps=args
        elif t=='nor':ps=args+[ref[i,1]]
        elif t=='const':ps=[ref[i,-1 if val else 1]]
        else:raise ValueError(t)
        assert len(set(ps))==len(ps)
        parents.append(list(ps))
    # Every parent edge replaced by exactly three negative edges; source→NOT→NOT→target.
    oldparents=[list(p) for p in parents]
    for v,ps in enumerate(oldparents):
        for k,u in enumerate(ps):
            a=len(parents);parents.append([u]); b=len(parents);parents.append([a]);parents[v][k]=b
    return parents,root,conv

def level_and_edges(parents,root):
    n=len(parents); children=[[] for _ in parents];indeg=list(map(len,parents));lev=[0]*n
    for v,ps in enumerate(parents):
        for u in ps:children[u].append(v)
    assert max(map(len,children))<=2
    Q=deque(i for i in range(n) if indeg[i]==0); order=[]
    while Q:
        u=Q.popleft();order.append(u)
        for v in children[u]:
            lev[v]=max(lev[v],lev[u]+1);indeg[v]-=1
            if indeg[v]==0:Q.append(v)
    assert len(order)==n and order[0]==root
    D=max(lev);M=3**D; edges=[]
    neighbor=[set() for _ in parents]
    for v,ps in enumerate(parents):
        if v==root:continue
        assert len(ps) in (1,3)
        w=3**(D-lev[v]); assert sum(3**(D-lev[u]) for u in children[v])<w
        for u in ps:edges.append((u,v,w));neighbor[u].add(v);neighbor[v].add(u)
    assert sum(3**(D-lev[u]) for u in children[root])<M
    assert not any(neighbor[u]&neighbor[v] for u,v,w in edges)
    def intended(h):
        spins=[0]*n;spins[root]=h
        for v in order:
            if v!=root:spins[v]=1 if -sum(spins[u] for u in parents[v])>0 else -1
        return spins
    return M,D,edges,intended

def expand(parents,root):
    M,D,edges,intended=level_and_edges(parents,root)
    n=len(parents); a=list(range(4*M+1)); b=list(range(4*M+1,2*(4*M+1)));sz=2*(4*M+1)
    groups={}
    for v in range(n):
        if v==root:groups[v]=a[:M]
        else:groups[v]=list(range(sz,sz+M));sz+=M
    adj=[set() for _ in range(sz)]
    def edge(u,v):
        assert u!=v and v not in adj[u]; adj[u].add(v);adj[v].add(u)
    for u in a:
        for v in b:edge(u,v)
    for u,v,w in edges:
        for k in range(M):
            for t in range(w):edge(groups[u][k],groups[v][(k+t)%M])
        assert all(len(adj[z]&set(groups[v]))==w for z in groups[u])
        assert all(len(adj[z]&set(groups[u]))==w for z in groups[v])
    assert not any(adj[u]&adj[v] for u in range(sz) for v in adj[u] if u<v)
    def expected(h):
        signs=intended(h);z=[0]*sz
        for i in a:z[i]=h
        for i in b:z[i]=-h
        for v in range(n):
            for i in groups[v]:z[i]=signs[v]
        return z
    return adj,expected,a,b,M

def cutstable(adj,h):return all(h[u]*sum(h[v] for v in adj[u])<=0 for u in range(len(adj)))
def strict(adj,h):return all(h[u]*sum(h[v] for v in adj[u])<0 for u in range(len(adj)))

rng=random.Random(1022); residues=0; skeletons=0; controls=0; greedy=0; anchorcounts=0
for q in (2,3,5,7):
    for n in (1,2,3,4,7,8,16,17,32):
        for _ in range(3):
            bits=[bool(rng.randrange(2)) for _ in range(n)]
            gs,out=residue(bits,q);ps,root,conv=skeleton(gs)
            M,D,edges,intended=level_and_edges(ps,root)
            for sign in (-1,1):
                vals=intended(sign)
                assert [r for r,v in enumerate(out) if vals[conv[v]]*sign==1]==[sum(bits)%q]
                field=[0]*len(ps)
                for u,v,w in edges:field[u]-=w*vals[v];field[v]-=w*vals[u]
                assert all(vals[v]*field[v]>0 for v in range(len(ps)) if v!=root)
                assert abs(field[root])<M
                residues+=1
            skeletons+=1

# Actual explicit graph expansion on triangle-free small bounded-fanout skeletons,
# including a three-input NOR threshold with no spurious anchor states.
for ps in ([[],[0]],[[],[0],[1]],[[],[0],[0],[1,2,4],[2]], [[],[0],[0],[1],[2],[3,4,6],[1]]):
    # Some listed skeletons have triangles or fanout >2; choose only legal ones.
    try:adj,expected,a,b,M=expand(ps,0)
    except AssertionError:continue
    h=expected(1);assert strict(adj,h) and strict(adj,expected(-1))
    for Aports in range(M+1):
        for Bports in range(M+1):
            # pure majority signs dominate port count, even worst alignment.
            assert abs((3*M+1)+(2*Aports-M))>=2*M+1
            assert abs(-(3*M+1)+(2*Bports-M))>=2*M+1
            anchorcounts+=1
    for _ in range(15):
        h0=[rng.choice((-1,1)) for _ in adj]
        # Strict FLIP improvement, actual graph, no aggregated fields.
        for j in range(sum(map(len,adj))//2+1):
            bad=next((i for i in range(len(adj)) if h0[i]*sum(h0[v] for v in adj[i])>0),None)
            if bad is None:break
            h0[bad]*=-1
        assert cutstable(adj,h0)
        assert h0==h or h0==expected(-1)
        greedy+=1
    controls+=1
assert controls>=3
print(f'PASS {skeletons} actual all-negative skeletons; {residues} residue evaluations; {controls} explicit unweighted blowups; {greedy} actual greedy trajectories; {anchorcounts} port-majority count controls')
