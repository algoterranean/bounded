from itertools import product
from collections import defaultdict
from functools import cache
from random import Random
rng=Random(1847)

def independent_add(B, vec):
    x=vec
    while x:
        i=x.bit_length()-1
        if i in B:x^=B[i]
        else:B[i]=x;return True
    return False

def in_span(B,v):
    while v:
        i=v.bit_length()-1
        if i not in B:return False
        v^=B[i]
    return True

class Network:
    def __init__(self,n,edges,scopes,tree):
        self.n=n;self.edges=edges;self.scopes=scopes;self.tree=tree
        self.inc=[tuple(i for i,(u,v,d) in enumerate(edges) if j in (u,v)) for j in range(n)]
        self.table=[]
        for v in range(n):
            self.table.append({(a,b):rng.randrange(2) for a in product((0,1),repeat=len(scopes[v])) for b in self.coordinates(self.inc[v])})
    @cache
    def coordinates(self,E):return tuple(product(*(range(self.edges[e][2]) for e in E)))
    @cache
    def info(self,S):
        A=set(S);outside=set(range(self.n))-A
        var=set().union(*(set(self.scopes[v]) for v in S));other=set().union(*(set(self.scopes[v]) for v in outside))
        E=tuple(i for i,(u,v,d) in enumerate(self.edges) if (u in A)!=(v in A))
        inner=tuple(i for i,(u,v,d) in enumerate(self.edges) if u in A and v in A)
        return tuple(sorted(var)),tuple(sorted(var&other)),E,inner
    def brute(self,S,label):
        _,_,E,inner=self.info(S);vec=0
        for j,b in enumerate(self.coordinates(E)):
            bit=0
            outer=dict(zip(E,b))
            for c in self.coordinates(inner):
                bond=outer|dict(zip(inner,c));val=1
                for v in S:
                    val &= self.table[v][tuple(label[s] for s in self.scopes[v]),tuple(bond[e] for e in self.inc[v])]
                    if not val:break
                bit^=val
            vec|=bit<<j
        return vec
    def paircontract(self,Ea,Eb,E,va,vb):
        shared=set(Ea)&set(Eb);index={x:i for i,x in enumerate(self.coordinates(E))};vec=0
        for i,a in enumerate(self.coordinates(Ea)):
            if not (va>>i)&1:continue
            da=dict(zip(Ea,a))
            for j,b in enumerate(self.coordinates(Eb)):
                if not (vb>>j)&1:continue
                db=dict(zip(Eb,b))
                if any(da[e]!=db[e] for e in shared):continue
                both=da|db;vec^=1<<index[tuple(both[e] for e in E)]
        return vec
    def solve(self,tree,check=True):
        if isinstance(tree,int):
            S=(tree,);V,I,E,_=self.info(S);C=[]
            for x in product((0,1),repeat=len(V)):
                label=dict(zip(V,x));C.append((label,self.brute(S,label)))
        else:
            Sa,Ra=self.solve(tree[0],check);Sb,Rb=self.solve(tree[1],check);S=tuple(sorted(Sa+Sb))
            V,I,E,_=self.info(S);Ea=self.info(Sa)[2];Eb=self.info(Sb)[2];C=[]
            for a,va in Ra:
                for b,vb in Rb:
                    if any(a[i]!=b[i] for i in a.keys()&b.keys()):continue
                    label=a|b;C.append((label,self.paircontract(Ea,Eb,E,va,vb)))
        bases=defaultdict(dict);rows=[]
        for label,v in C:
            assert set(label)==set(V)
            if check:assert self.brute(S,label)==v
            cls=tuple(label[i] for i in I)
            if independent_add(bases[cls],v):rows.append((label,v))
        assert len(rows)<=2**len(I)*len(self.coordinates(E))
        if check:
            for x in product((0,1),repeat=len(V)):
                label=dict(zip(V,x));cls=tuple(label[i] for i in I)
                assert in_span(bases[cls],self.brute(S,label));global assignment_controls;assignment_controls+=1
            global join_controls;join_controls+=len(C)
        return S,rows
    def evaluate(self,tree,label):
        if isinstance(tree,int):return (tree,),self.brute((tree,),label)
        Sa,va=self.evaluate(tree[0],label);Sb,vb=self.evaluate(tree[1],label);S=tuple(sorted(Sa+Sb));return S,self.paircontract(self.info(Sa)[2],self.info(Sb)[2],self.info(S)[2],va,vb)

def tree(leaves):
    if len(leaves)==1:return leaves[0]
    cut=rng.randrange(1,len(leaves));return tree(leaves[:cut]),tree(leaves[cut:])

assignment_controls=join_controls=0
fixtures=parallel=repeated=nonzero=0
for trial in range(180):
    n=rng.randint(2,6);q=rng.randint(1,5)
    scopes=[tuple(sorted(rng.sample(range(q),rng.randrange(1,min(q,3)+1)))) for _ in range(n)]
    edges=[]
    for _ in range(rng.randint(1,6)):
        u,v=sorted(rng.sample(range(n),2));edges.append((u,v,rng.choice((2,2,3))))
    parallel+=len({(u,v) for u,v,d in edges})<len(edges)
    repeated+=sum(map(len,scopes))>len(set().union(*map(set,scopes)))
    leaves=list(range(n));rng.shuffle(leaves);t=tree(leaves);N=Network(n,edges,scopes,t)
    S,R=N.solve(t);true_exists=any(N.brute(S,dict(zip(N.info(S)[0],bits))) for bits in product((0,1),repeat=len(N.info(S)[0])))
    assert bool(R)==true_exists
    if R:assert N.evaluate(t,R[0][0])[1]==1;nonzero+=1
    fixtures+=1
print('exact branching networks:',fixtures,'parallel wire cases:',parallel,'repeated guess cases:',repeated,'nonzero roots:',nonzero)
print('partial assignment span checks:',assignment_controls,'actual candidate vector/label checks:',join_controls)
# Branching binary factor trees, explicit decomposition recursively combines factor with
# child regions. Repeated guess bit local to parent-child edge, d=4 per actual wire.
# Direct exhaustive internal bond contraction would be 4^62 for largest case.
for n in (7,15,31,63):
    edges=[((v-1)//2,v,4) for v in range(1,n)];scopes=[tuple(i for i,(u,v,d) in enumerate(edges) if j in (u,v)) for j in range(n)]
    def dec(v):
        if 2*v+1>=n:return v
        return ((v,dec(2*v+1)),dec(2*v+2))
    t=dec(0);N=Network(n,edges,scopes,t);S,R=N.solve(t,False)
    assert R  # deterministic seed yields nonzero in all listed fixtures
    assert N.evaluate(t,R[0][0])[1]==1
    print('large tree factors:',n,'shared guess bits:',n-1,'bond assignments nominal:',4**(n-1),'actual accepted label bits:',len(R[0][0]))
