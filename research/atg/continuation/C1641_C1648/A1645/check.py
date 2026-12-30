from itertools import product
from random import Random
rng=Random(1645)
def bits(n):return list(product((0,1),repeat=n))
def val(f,w):return all(any(w[j]==p for j,p in c)for c in f)
def raw(f):
    z=[]
    for c in f:
        z += [0,0,0]
        for j,p in c:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def inv_cnf(n,fun,image):
    # explicit finite truth table compiler for toy finite controls only
    return [[(j,1-b)for j,b in enumerate(w)]for w in bits(n)if fun(w)!=image]
def bank(G,n):
    G=[tuple(dict.fromkeys(c))for c in G if not any((j,1-p)in c for j,p in c)]
    m=len(G);z=list(range(n,n+m));A=[]
    for j,c in enumerate(G):
        A.append(list(c)+[(z[i],1)for i in range(m)if i!=j])
        for v,p in c:A.append([(z[j],0),(v,1-p)]+[(z[i],1)for i in range(m)if i!=j])
    for i in range(m):
        for j in range(i+1,m):A.append([(z[i],0),(z[j],0)])
    return A,m
lifts=recovery=projection=0
for _ in range(200):
    m=rng.randrange(1,5);N=m+2
    def g(w):return tuple(w[i]^w[(i+1)%len(w)]for i in range(len(w)))
    x=rng.choice(bits(N));y=rng.choice(bits(m))
    X=inv_cnf(N,g,g(x));Y=inv_cnf(m,g,g(y))
    assert val(X,x) and val(Y,y)
    # explicit canonical fuel of 2^m steps enumerates all possible preimages.
    fuel=(1,)*(1<<m)
    yy=next(w for k,w in enumerate(bits(m))if k<len(fuel)and val(Y,w))
    assert g(yy)==g(y);recovery+=1
    G=X+[[(j+N,b)for j,b in c]for c in Y];A,s=bank(G,N+m)
    w=x+yy+(0,)*s
    assert raw(A)[-1]==1 and val(A,w);lifts+=1
    assert val(X,w[:N]) and val(Y,w[N:N+m]);projection+=1
scale=0
# epsilon=1/2, a=2, k=6 -> k epsilon=3>a.
# Compare logarithmic circuit budgets; no huge power needed.
for m in range(100,1000):
    N=m**6;a=2;epsPower=m**3
    for c in (1,3,6,10):
        assert c*m**a+10*c*N.bit_length()<epsPower

    scale+=1
print('toy actual bank lifts',lifts,'Y fuel recoveries',recovery,'joint projections',projection,'large-X scale controls',scale)

for j in range(30,51):
    m=1<<j;N=m**6
    assert 10*10*N.bit_length()<int(m**.5)
print('small-Y polynomial-vs-exponent controls',21)
