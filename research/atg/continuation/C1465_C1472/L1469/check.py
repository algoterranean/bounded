from itertools import product
from random import Random

# Test selector factors in actual finite products of Boolean algebras; this isolates
# algebraic mechanism, not full native PV checker or infinite consistency.
def partitions(n):
    def gen(a,m):
        if len(a)==n: yield tuple(a); return
        for x in range(m+2): yield from gen(a+[x],max(m,x))
    yield from gen([0],0)

def M(b,x,y,k):return (b&x)|(((1<<k)-1)^b)&y

def congr(p,k,swap=False):
    n=1<<k
    # unary complement, arbitrary binary coordinatewise and, actual selector,
    # optional non-coordinatewise Skolem function that swaps first two coords.
    ops=[(1,lambda x: n-1-x),(2,lambda x,y:x&y),(3,lambda b,x,y:M(b,x,y,k))]
    if swap:ops.append((1,lambda x: (x&~3)|((x&1)<<1)|((x&2)>>1)))
    for ar,op in ops:
        d={}
        for args in product(range(n),repeat=ar):
            key=tuple(p[a] for a in args); out=p[op(*args)]
            if d.setdefault(key,out)!=out:return False
    return True

def inclusion(p,q):return all(p[i]!=p[j] or q[i]==q[j] for i in range(len(p)) for j in range(len(p)))
checks=0; maxchecks=0
for k in (1,2,3):
    n=1<<k; D=range(n)
    for b,x,y,z in product(D,repeat=4):
        assert M(b,x,x,k)==x
        assert M(b,M(b,x,y,k),z,k)==M(b,x,z,k)
        assert M(b,x,M(b,y,z,k),k)==M(b,x,z,k)
        assert M(b,b,n-1,k)==n-1 and M(b,b,0,k)==b
        checks+=1
    ps=[p for p in partitions(n) if p[0]!=p[n-1] and congr(p,k)]
    maxs=[p for p in ps if all(p==q or not inclusion(p,q) for q in ps)]
    for p in maxs:
        assert all(p[b] in (p[0],p[n-1]) for b in D);maxchecks+=1
# Removing Skolem mixing can destroy the conclusion even on two-coordinate product.
ps=[p for p in partitions(4) if p[0]!=p[3] and congr(p,2,True)]
assert ps==[(0,1,2,3)]
assert ps[0][1] not in (ps[0][0],ps[0][3])

# Exact actual finite term pattern: random ground equation/operation DAGs, compare
# standard union-find closure against independent graph-component closure with explicit
# source merge trace. Check separating dual or path decomposition over local rings.
rng=Random(1469); closure=0; mods=0
for _ in range(500):
    n=rng.randrange(4,24); ops=[]
    for i in range(2,n):ops.append((i,rng.randrange(3),(rng.randrange(i),rng.randrange(i))))
    edges=[tuple(rng.sample(range(n),2)) for i in range(rng.randrange(5))]
    par=list(range(n))
    def find(i):
        while par[i]!=i:i=par[i]
        return i
    def merge(i,j):
        a,b=find(i),find(j)
        if a==b:return False
        par[b]=a;return True
    for i,j in edges:merge(i,j)
    change=True
    while change:
        change=False
        for i,f,a in ops:
            for j,g,b in ops:
                if f==g and all(find(x)==find(y) for x,y in zip(a,b)):
                    change=merge(i,j) or change
    trace=edges[:]
    def reach(i):
        seen={i}; todo=[i]
        while todo:
            x=todo.pop()
            for a,b in trace:
                if a==x and b not in seen:seen.add(b);todo.append(b)
                if b==x and a not in seen:seen.add(a);todo.append(a)
        return seen
    change=True
    while change:
        change=False
        for i,f,a in ops:
            for j,g,b in ops:
                if f==g and all(y in reach(x) for x,y in zip(a,b)) and j not in reach(i):
                    trace.append((i,j));change=True
    for i,j in product(range(n),repeat=2):assert (find(i)==find(j))==(j in reach(i));closure+=1
    if 1 not in reach(0):
        d=[int(i in reach(0)) for i in range(n)]
        for q in (2,3,4,5,7,8,9,16,25):
            assert all((d[i]-d[j])%q==0 for i,j in trace) and (d[0]-d[1])%q==1;mods+=1
    else:
        parent={0:None};queue=[0]
        while queue and 1 not in parent:
            x=queue.pop(0)
            for a,b in trace:
                for i,j in ((a,b),(b,a)):
                    if i==x and j not in parent:parent[j]=x;queue.append(j)
        vec=[0]*n;x=1
        while x!=0:y=parent[x];vec[y]+=1;vec[x]-=1;x=y
        assert vec==[1,-1]+[0]*(n-2)
        for q in (2,3,4,5,7,8,9,16,25):assert [a%q for a in vec]==[1,q-1]+[0]*(n-2);mods+=1
print(checks,'selector identities;',maxchecks,'maximal quotient tests; one omitted-mixing countermodel;',closure,'congruence controls;',mods,'modular path/dual controls')
