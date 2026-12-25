"""Exact integer controls for G1019. Dense A has every unlisted entry zero."""
from collections import defaultdict, deque
from itertools import product
import random

class Circuit:
    def __init__(self): self.g=[]
    def add(self,t,*args,val=None):
        v=len(self.g); self.g.append((t,list(args),val)); return v
    def gate(self,t,*args): return self.add(t,*args)
    def inp(self,val): return self.add('const',val=val)
    def disj(self,terms):
        if not terms:return self.inp(False)
        while len(terms)>1:
            terms=[self.gate('or',terms[i],terms[i+1]) if i+1<len(terms) else terms[i]
                   for i in range(0,len(terms),2)]
        return terms[0]

def residue_circuit(bits,q):
    c=Circuit()
    blocks=[]
    for b in bits:
        x=c.inp(b)
        blocks.append([c.gate('not',x),x]+[c.inp(False) for _ in range(q-2)])
    while len(blocks)>1:
        out=[]
        for i in range(0,len(blocks),2):
            if i+1==len(blocks):out.append(blocks[i]);continue
            a,b=blocks[i:i+2]
            out.append([c.disj([c.gate('and',a[j],b[(r-j)%q]) for j in range(q)]) for r in range(q)])
        blocks=out
    return c,blocks[0]

def make(c):
    # Source gate expressions are immutable until we explicitly replace uses.
    nodes=[(t,list(args),val) for t,args,val in c.g]
    n_orig=len(nodes)
    uses=defaultdict(list)
    for v,(t,args,val) in enumerate(nodes):
        for k,u in enumerate(args): uses[u].append((v,k))
    def copy_tree(u,ports):
        if len(ports)==1:
            v,k=ports[0]; nodes[v][1][k]=u;return
        mid=len(ports)//2
        for part in (ports[:mid],ports[mid:]):
            a=len(nodes);nodes.append(('copy',[u],None));copy_tree(a,part)
    for u,ports in uses.items():
        if len(ports)>1: copy_tree(u,ports)
    # Make private reference copies for every threshold margin and clamped input.
    biased=[v for v,(t,args,val) in enumerate(nodes) if t in ('and','or','const')]
    a=len(nodes);nodes.append(('anchor',[],None))
    a2=len(nodes);nodes.append(('clone',[],None))
    refs={}
    def ref_tree(u,vs):
        if not vs:return
        if len(vs)==1:refs[vs[0]]=u;return
        mid=len(vs)//2
        for part in (vs[:mid],vs[mid:]):
            r=len(nodes);nodes.append(('copy',[u],None));ref_tree(r,part)
    # If only one reference use, let root be its private input.
    ref_tree(a,biased)
    parents=[]
    for v,(t,args,val) in enumerate(nodes):
        if t in ('anchor','clone'): ps=[]
        elif t=='copy':ps=[(args[0],1)]
        elif t=='not':ps=[(args[0],-1)]
        elif t=='const':ps=[(refs[v],1 if val else -1)]
        elif t in ('and','or'):ps=[(args[0],1),(args[1],1),(refs[v],-1 if t=='and' else 1)]
        else:raise ValueError(t)
        assert len(set(u for u,_ in ps))==len(ps)
        parents.append(ps)
    n=len(nodes);indeg=[len(ps) for ps in parents];ch=[[] for _ in range(n)];lev=[0]*n
    for v,ps in enumerate(parents):
        for u,s in ps:ch[u].append(v)
    assert max(map(len,ch))<=2
    todo=deque(i for i in range(n) if indeg[i]==0);order=[]
    while todo:
        u=todo.popleft();order.append(u)
        for v in ch[u]:
            lev[v]=max(lev[v],lev[u]+1)
            indeg[v]-=1
            if indeg[v]==0:todo.append(v)
    assert len(order)==n
    D=max(lev); adj=[{} for _ in range(n)]
    def edge(u,v,w):
        assert u!=v and v not in adj[u]
        adj[u][v]=w;adj[v][u]=w
    for v,ps in enumerate(parents):
        if v in (a,a2):continue
        Q=8**(D-lev[v])
        for u,s in ps:edge(u,v,s*Q)
        assert sum(8**(D-lev[u]) for u in ch[v]) < Q
    edge(a,a2,8**D)
    assert max(map(len,adj))<=5
    assert max(abs(w) for row in adj for w in row.values())==8**D
    def intended(sign):
        h=[0]*n;h[a]=h[a2]=sign
        for v in order:
            if v in (a,a2):continue
            H=sum(s*h[u] for u,s in parents[v]);assert H!=0
            h[v]=1 if H>0 else -1
        return h
    return adj,a,D,intended

def stable(adj,h):return all(h[v]*sum(w*h[u] for u,w in row.items())>=0 for v,row in enumerate(adj))
def energy(adj,h):return sum(w*h[v]*h[u] for v,row in enumerate(adj) for u,w in row.items() if u>v)
def check_delta(adj,h):
    E=energy(adj,h)
    for i,row in enumerate(adj):
        k=h.copy();k[i]*=-1
        assert energy(adj,k)-E==-2*h[i]*sum(w*h[j] for j,w in row.items())
def matrix(h):return [[x*y for y in h] for x in h]

rng=random.Random(1019);networks=0;states=0;delta=0;rescases=0;greedy=0
# Exhaustive two-input circuits AND and OR, copy, negation, nested fanout where size permits.
for a,b in product((False,True),repeat=2):
    for typ in ('and','or'):
        c=Circuit();x=c.inp(a);y=c.inp(b);z=c.gate(typ,x,y)
        adj,root,D,intended=make(c)
        h=intended(1);assert stable(adj,h)
        good=[]
        for h0 in product((-1,1),repeat=len(adj)):
            states+=1
            if stable(adj,h0):good.append(list(h0))
        assert sorted(good)==sorted([h,[-x for x in h]])
        assert matrix(good[0])==matrix(good[1])
        assert (h[z]*h[root]==1)==((a and b) if typ=='and' else (a or b))
        for _ in range(4):check_delta(adj,[rng.choice((-1,1)) for _ in adj]);delta+=1
        networks+=1
# Random ordinary circuit including repeated operands, high fanout normalized by copy trees.
for _ in range(55):
    c=Circuit();vals=[]
    for j in range(3):b=bool(rng.randrange(2));c.inp(b);vals.append(b)
    for j in range(5):
        typ=rng.choice(('and','or','not','copy'));i=rng.randrange(len(c.g));k=rng.randrange(len(c.g))
        if typ=='and':c.gate(typ,i,k);vals.append(vals[i] and vals[k])
        elif typ=='or':c.gate(typ,i,k);vals.append(vals[i] or vals[k])
        elif typ=='not':c.gate(typ,i);vals.append(not vals[i])
        else:c.gate(typ,i);vals.append(vals[i])
    adj,root,D,intended=make(c);h=intended(1)
    assert stable(adj,h) and stable(adj,[-x for x in h])
    assert all((h[i]*h[root]==1)==vals[i] for i in range(len(vals)))
    check_delta(adj,[rng.choice((-1,1)) for _ in adj]);delta+=1
    h0=[rng.choice((-1,1)) for _ in adj]
    for k in range(10000):
        bad=next((i for i,row in enumerate(adj) if h0[i]*sum(w*h0[u] for u,w in row.items())<0),None)
        if bad is None:break
        h0[bad]*=-1
    else:raise AssertionError('control exceeded step limit')
    assert h0==h or h0==[-x for x in h];greedy+=1
    networks+=1
for q in (2,3,5,7):
    for n in (1,2,3,4,7,8,16,17,32):
        for _ in range(3):
            bits=[bool(rng.randrange(2)) for _ in range(n)]
            c,outs=residue_circuit(bits,q);adj,root,D,intended=make(c)
            for sg in (-1,1):
                h=intended(sg);assert stable(adj,h)
                got=[r for r,v in enumerate(outs) if h[v]*h[root]==1]
                assert got==[sum(bits)%q];rescases+=1
print(f'PASS {networks} network controls; {states} exhaustive states; {delta} exact all-coordinate energy differences; {greedy} greedy traces; {rescases} full fixed-prime circuit output checks')
