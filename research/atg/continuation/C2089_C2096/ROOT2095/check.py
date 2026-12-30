from itertools import product
import random
def cone(g,a,B):
    seen={a}; todo=[a]
    while todo:
        v=todo.pop()
        for w in g[v]:
            if w not in seen:
                seen.add(w)
                if len(seen)>B:return None
                todo.append(w)
    return seen
def rank(g,a,B):
    s=cone(g,a,B)
    return None if s is None else (len(s), sorted(s).index(a))
def check(g,B):
    N=len(g); allowed=[]
    I=set().union(*g)
    count=0
    for v in range(N):
        S=cone(g,v,B)
        if S is None:continue
        for w in g[v]:
            T=cone(g,w,B)
            assert T is not None and T<=S
            assert (T==S)==(v in T)
            accept=(v not in T or w<v)
            assert accept==(rank(g,w,B)<rank(g,v,B))
            if v not in I:assert accept
            if accept:allowed.append((v,w))
            count+=1
        if len(I)<B and v not in I:
            assert S<={v}|I
    def walk(v,seen):
        assert v not in seen
        if not any(a==v for a,b in allowed):return len(seen)+1
        return max(walk(w,seen|{v}) for a,w in allowed if a==v)
    for v in range(N):
        if cone(g,v,B) is not None: assert walk(v,set())<=B
    return count,len(allowed)
graphs=edges=allowed=0
for n in range(1,5):
    options=[{j for j in range(n) if (s>>j)&1} for s in range(2**n)]
    for g in product(options,repeat=n):
        graphs+=1
        for B in range(1,n+1):
            x,y=check(g,B);edges+=x;allowed+=y
rng=random.Random(2095);labels=matches=0
# Portfolio with two distinct pairs per edge and a unique actual matching pair.
# An outside-image target has every edge tested even if first candidate fails.
for _ in range(3000):
    n=rng.randrange(3,20); g=[set(rng.sample(range(1,n),rng.randrange(1,min(5,n)))) for _ in range(n)]
    pairs=[(p,i) for p in sorted(g[0]) for i in range(2)]
    chosen=rng.choice(pairs)
    checked=[]
    for p,i in pairs:
        assert rank(g,p,n)<rank(g,0,n)
        checked.append((p,i))
        if (p,i)==chosen:break
    assert checked[-1]==chosen
    labels+=len(checked);matches+=1
print("exhaustive directed graphs:",graphs,"complete-cone inspected edges:",edges,"admitted:",allowed)
print("outside-image portfolio cases:",matches,"ordered labels replayed:",labels)
