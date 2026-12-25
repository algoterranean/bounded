"""Finite structural checks for explicit bitonic payload cube minors."""
from itertools import combinations
from collections import defaultdict, Counter

def edge(g,a,b):
    assert a!=b
    g[a].add(b);g[b].add(a)

def check(h,bit):
    N=1<<h;g=defaultdict(set);groups=[set() for _ in range(N)];bags=[]
    def p(i,l):return ('p',i,l)
    for i in range(N):groups[i].update(p(i,l) for l in range(h+1))
    for l,b in enumerate(reversed(range(h))):
        bag={p(i,k) for i in range(N) for k in (l,l+1)}
        for i in range(N):
            j=i^(1<<b)
            if i>j:continue
            if not bit:
                for x,y in combinations([p(i,l),p(j,l),p(i,l+1),p(j,l+1)],2):edge(g,x,y)
            else:
                s=('swap',i,j,l);bag.add(s)
                for a,z in ((i,j),(j,i)):
                    same=('same',a,l);cross=('cross',a,l)
                    groups[a].update((same,cross));bag.update((same,cross))
                    # Tseitin AND and OR clause scopes.
                    for scope in ((s,p(a,l),same),(s,p(z,l),cross),(same,cross,p(a,l+1))):
                        for x,y in combinations(scope,2):edge(g,x,y)
        bags.append(bag)
    owner={}
    for i,S in enumerate(groups):
        for x in S:
            assert x not in owner;owner[x]=i
        seen={next(iter(S))};todo=list(seen)
        while todo:
            for y in g[todo.pop()]&S-seen:seen.add(y);todo.append(y)
        assert seen==S
    quotient={tuple(sorted((owner[x],owner[y]))) for x in owner for y in g[x] if y in owner and owner[x]!=owner[y]}
    cube={tuple(sorted((i,i^(1<<b)))) for i in range(N) for b in range(h)}
    assert cube<=quotient
    # Exact layer graph decomposition; each vertex lifespan contiguous.
    all_bag_vertices=set.union(*bags)
    assert set(g)<=all_bag_vertices
    for x in g:
        loc=[i for i,B in enumerate(bags) if x in B]
        assert loc==list(range(loc[0],loc[-1]+1))
        for y in g[x]:assert any(x in B and y in B for B in bags)
    return len(cube),max(map(len,bags))
for h in range(1,8):
    a=check(h,False);b=check(h,True)
    assert a[0]==b[0]==h*(1<<h)//2
visits=0
for h in range(1,7):
    N=1<<h;count=Counter()
    for a in range(N):
        for b in range(N):
            for k in range(h+1):
                # replace k most significant coordinates
                mask=((1<<k)-1)<<(h-k)
                z=(b&mask)|(a&~mask)
                count[k,z]+=1;visits+=1
    assert len(count)==(h+1)*N and set(count.values())=={N}
print(f'L500 cube-minor controls 14 exact high-level/mux graphs to 128 wires, {visits} canonical stage visits; all branch and layer-bag checks passed')
