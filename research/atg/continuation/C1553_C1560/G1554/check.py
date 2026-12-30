from itertools import product
import random
rng=random.Random(1554)
def vec(k): return list(product(range(2),repeat=k))
def add(a,b): return tuple(x^y for x,y in zip(a,b))
def mv(A,z): return tuple(sum(ai*zi for ai,zi in zip(a,z))%2 for a in A)
def rnd(m,n): return [tuple(rng.randrange(2) for _ in range(n)) for _ in range(m)]
def rank(A):
    if not A:return 0
    rows=[list(r) for r in A]; m=len(rows); n=len(rows[0]); j=0
    for c in range(n):
        i=next((i for i in range(j,m) if rows[i][c]),None)
        if i is None:continue
        rows[j],rows[i]=rows[i],rows[j]
        for i in range(j+1,m):
            if rows[i][c]:rows[i]=list(add(rows[i],rows[j]))
        j+=1
        if j==m:break
    return j
def tr(A):return list(zip(*A))
def nullleft(A):
    return [l for l in vec(len(A)) if not any(mv(tr(A),l))]
def lt(A,m):
    return [tuple(row[:m]) for row in A]
def rt(A,m):
    return [tuple(row[m:]) for row in A]
compat=lift=dense=quot=0
for _ in range(120):
    m,k,t,q=[rng.randrange(1,4) for _ in range(4)];n=m+k
    A=rnd(q,n); C=rnd(t,n); M=A+C; B=rnd(q,t)
    c=tuple(rng.randrange(2) for _ in range(q))
    # arbitrary nonlinear residual table
    ys=vec(t); phi={y:tuple(rng.randrange(2) for _ in range(t)) for y in ys}
    left=nullleft(M); mm=lt(M,m); mb=rt(M,m); jm=nullleft(mm)
    d=rank(M)-rank(mm)
    total=0
    for y in ys:
        rhs=add(c,mv(B,phi[y]))+y
        valid=[z for z in vec(n) if mv(M,z)==rhs]
        assert bool(valid)==(not any(mv(left,rhs)))
        compat+=1
        if rank(A)==q:
            ay=rhs[:q]
            z0=next(z for z in vec(n) if mv(A,z)==ay)
            W={mv(C,z) for z in vec(n) if not any(mv(A,z))}
            assert bool(valid)==(add(y,mv(C,z0)) in W)
            quot+=1
        if not valid:continue
        assert len(valid)==2**(n-rank(M))
        total+=len(valid);lift+=1
        bs={z[m:] for z in valid}
        assert bs=={b for b in vec(k) if not any(mv(jm,add(rhs,mv(mb,b))))}
        assert len(bs)==2**(k-d);dense+=1
    assert total==sum(mv(A,z)==add(c,mv(B,phi[mv(C,z)])) for z in vec(n))
# Structured nonlinear phi factoring through quotient, actual random A,C and all y.
qctrl=0
for _ in range(80):
    n,q,t=5,2,3
    A=rnd(q,n)
    if rank(A)!=q: continue
    C=rnd(t,n); B=rnd(q,t); c=tuple(rng.randrange(2) for _ in range(q))
    W={mv(C,z) for z in vec(n) if not any(mv(A,z))}
    # Use all orthogonal rows (not necessarily independent) to encode quotient.
    pi=[r for r in vec(t) if all(not any(mv([r],w)) for w in W)]
    quotients={mv(pi,y) for y in vec(t)}
    phi={a:tuple(rng.randrange(2) for _ in range(t)) for a in quotients}
    scan={}
    for y in vec(t):
        a=mv(pi,y); rhs=add(c,mv(B,phi[a]))
        z0=next(z for z in vec(n) if mv(A,z)==rhs)
        accepted=any(mv(A,z)==rhs and mv(C,z)==y for z in vec(n))
        assert accepted==(a==mv(pi,mv(C,z0)))
        assert a not in scan or scan[a]==accepted
        scan[a]=accepted;qctrl+=1
print(f"exact compatibility={compat}; compatible fibres={lift}; dense masks={dense}; quotient both directions={quot}; descending quotient controls={qctrl}")
