from itertools import permutations, combinations, product
import random

def sw(x,a,b):
    return b if x==a else a if x==b else x

def allocate(X,Y):
    if not X: return []
    x,*A=X; y,*B=Y
    return [(x,y)]+allocate([sw(z,x,y) for z in A],B)

def image(x,L):
    for a,b in L: x=sw(x,a,b)
    return x

count=0
for n in range(1,7):
    for d in range(min(n,3)+1):
        for X in permutations(range(n),d):
            for Y in permutations(range(n),d):
                L=allocate(list(X),list(Y))
                assert tuple(image(x,L) for x in X)==Y
                assert len(set(image(x,L) for x in range(n)))==n
                count+=1

r=random.Random(2705)
tests=ports=0
for n in range(4,15):
    for _ in range(50):
        d=r.randrange(n)
        X=r.sample(range(n),d); m=n-d; Y=list(range(m,n))
        L=allocate(X,Y)
        H={tuple(sorted((u,v))) for u,v in combinations(range(m),2) if r.getrandbits(1)}
        G={tuple(sorted((u,v))) for u,v in combinations(range(n),2)
           if tuple(sorted((image(u,L),image(v,L)))) in H}
        assert not any(i in X or j in X for i,j in G)
        bank=[tuple(r.sample(range(n),r.randrange(min(n,4)+1))) for _ in range(12)]
        # Raw gate inputs are literal clique predicates on fixed source rows.
        def val(T,H): return all(tuple(sorted(p)) in H for p in combinations(T,2))
        for T in bank:
            assert val(T,G)==val(tuple(image(x,L) for x in T),H)
            ports+=1
        for k in (2,3):
            assert sum(val(T,G) for T in combinations(range(n),k))==sum(val(T,H) for T in combinations(range(n),k))
        tests+=1
print(f"PASS {count} exact finite allocations, {tests} graph transports, {ports} source ports")
