"""Synthetic finite checks of E533 mixed guarded Horn/2-CNF test.
No actual PV-stage solve or EF checker."""
from itertools import product
from random import Random
rng=Random(533)

def active(body,labels): return all(labels[a]==labels[b] for a,b in body)
def sat_clause(c,bits):
    return any(bits[i]==sign for i,sign in c)
def fragment_ok(T,M,labels,bits):
    return all(not active(g,labels) or (h is not None and active([h],labels))
               for g,h in T) and all(not active(g,labels) or sat_clause(c,bits)
                                    for g,c in M)
def least(T,n):
    labels=list(range(n))
    while True:
        changed=False
        for g,h in T:
            if not active(g,labels): continue
            if h is None: return None
            a,b=h
            if labels[a]!=labels[b]:
                i,j=labels[a],labels[b]
                labels=[i if x==j else x for x in labels]; changed=True
        if not changed:return labels
def twosat(clauses,k):
    adj=[set() for _ in range(2*k)]
    for c in clauses:
        if not c:return False
        (x,a),(y,b)=c if len(c)==2 else c*2
        p=2*x+a; q=2*y+b
        adj[p^1].add(q); adj[q^1].add(p)
    reach=[]
    for i in range(2*k):
        seen={i}; todo=[i]
        while todo:
            z=todo.pop()
            for v in adj[z]-seen:seen.add(v);todo.append(v)
        reach.append(seen)
    return all(not(i^1 in reach[i] and i in reach[i^1]) for i in range(0,2*k,2))
def solve(T,M,n,k):
    labels=least(T,n)
    return labels is not None and twosat([c for g,c in M if active(g,labels)],k)
def brute(T,M,n,k):
    return any(fragment_ok(T,M,l,b) for l in product(range(n),repeat=n)
               for b in product((0,1),repeat=k))
def pair(n): return (rng.randrange(n),rng.randrange(n))
def body(n):return [pair(n) for _ in range(rng.randrange(3))]
def lit(k):return (rng.randrange(k),rng.randrange(2))
checks=func=rel=0
for _ in range(300):
    n,k=rng.randrange(1,5),rng.randrange(1,4)
    T=[(body(n),None if rng.random()<.12 else pair(n)) for _ in range(rng.randrange(8))]
    M=[(body(n),[lit(k) for _ in range(rng.randrange(1,3))]) for _ in range(rng.randrange(10))]
    assert solve(T,M,n,k)==brute(T,M,n,k); checks+=1
    g=body(n); h=pair(n); P=T+[((),x) for x in g]
    a=least(P,n)
    redundantF=(not solve(P,M,n,k) or active([h],a))
    assert redundantF==(not brute(P+[([h],None)],M,n,k));func+=1
    x,y=rng.randrange(k),rng.randrange(k)
    N=M+[((),[(x,1),(y,1)]),((),[(x,0),(y,0)])]
    assert (not solve(P,N,n,k))==(not brute(P,N,n,k));rel+=1
print(f"fragment_checks={checks} function_redundancy={func} relation_redundancy={rel}")
