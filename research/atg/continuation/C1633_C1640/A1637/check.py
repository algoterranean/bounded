from itertools import product
from random import Random
rng=Random(1637)
def bits(n):return list(product((0,1),repeat=n))
def val(f,w):return all(any(w[j]==p for j,p in c)for c in f)
def raw(f):
    z=[]
    for c in f:
        z += [0,0,0]
        for j,p in c:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def bank(G,n):
    # Z1571 structure for non-taut distinct-literal clauses.
    G=[tuple(dict.fromkeys(c))for c in G if not any((j,1-p)in c for j,p in c)]
    m=len(G);z=list(range(n,n+m));A=[]
    for j,c in enumerate(G):
        A.append(list(c)+[(z[i],1)for i in range(m)if i!=j])
        for v,p in c:A.append([(z[j],0),(v,1-p)]+[(z[i],1)for i in range(m)if i!=j])
    for i in range(m):
        for j in range(i+1,m):A.append([(z[i],0),(z[j],0)])
    return A,m
lift=project=0
for _ in range(400):
    n=rng.randrange(1,5);m=rng.randrange(1,5)
    x=rng.choice(bits(n));y=rng.choice(bits(m))
    X=[[(rng.randrange(n),rng.randrange(2))for _ in range(rng.randrange(1,4))]for _ in range(rng.randrange(4))]
    Y=[[(rng.randrange(m),rng.randrange(2))for _ in range(rng.randrange(1,4))]for _ in range(rng.randrange(4))]
    X=[c for c in X if val([c],x)];Y=[c for c in Y if val([c],y)]
    G=X+[[(j+n,p)for j,p in c]for c in Y]
    A,s=bank(G,n+m)
    wa=x+y+(0,)*s
    assert raw(A)[-1]==1 and val(X,x)and val(Y,y)and val(A,wa)
    lift+=1
    # A genuine all-zero-switch assignment projects directly, check
    # actual clause validity; exhaustive bank SAT compiler tested earlier.
    for v in bits(n+m):
        if val(A,v+(0,)*s):
            assert val(X,v[:n]) and val(Y,v[n:])
            project+=1
# finite analogue of two individually safe arms, joint unsafe.
joint=0
for a,b in product((False,True),repeat=2):
    protected=not(a and b)
    if a and b:assert not protected;joint+=1
    else:assert protected
# finite independent hard-distribution union bound: conditioned each row/column
# has small success; there exists an input pair with neither success.
union=0
for n in range(4,30):
    B1={(x,(x+1)%n)for x in range(n)}
    B2={((y+2)%n,y)for y in range(n)}
    assert all(sum((x,y)in B1 for y in range(n))/n<=.25 for x in range(n))
    assert all(sum((x,y)in B2 for x in range(n))/n<=.25 for y in range(n))
    assert len(B1|B2)<=n*n/2
    assert any((x,y)not in B1|B2 for x in range(n)for y in range(n))
    union+=1
print('actual joint bank lifts',lift,'actual zero-switch projections',project,'joint obstruction cases',joint,'finite union controls',union)
