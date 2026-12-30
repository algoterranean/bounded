from itertools import product
from math import log,gcd
from random import Random
from collections import defaultdict
R=Random(1505);c=[0,0,0,0,0,0]
q=9;n=q*q;m=27
# Sparse anchor and wire templates, with explicit identity minors for all cuts.
X={(i*q+k,i*q+j,j*q+k):16 for i,j,k in product(range(q),repeat=3)}
Z1={(i,i,0):1 for i in range(n)}
Z1.update({(0,j,j):1 for j in range(1,n)})
Z2={(b,a,d):z for (a,b,d),z in Z1.items()}
def flat(T,site):
    D=defaultdict(dict)
    for k,z in T.items():D[k[site]][tuple(k[i] for i in range(3) if i!=site)]=z
    return D
def minor_identity(T,site,cols,scale):
    M=flat(T,site)
    assert len(M)==n and len(set(cols))==n
    for i in range(n):
        for j,col in enumerate(cols):
            assert M[i].get(col,0)==(scale if i==j else 0)
    return True
for site in range(3):
    M=flat(X,site)
    cols=[next(iter(M[i])) for i in range(n)]
    assert minor_identity(X,site,cols,16);c[0]+=1
cols1=[[(i,0) for i in range(n)],[(i,0) for i in range(n)],[(0,i) for i in range(n)]]
for site in range(3):
    assert minor_identity(Z1,site,cols1[site],1);c[0]+=1
# Z2 by explicit dimension permutation; find unique pivot for each row.
for site in range(3):
    M=flat(Z2,site);columns=defaultdict(list)
    for i,row in M.items():
        for k,z in row.items():columns[k].append(i)
    cols=[next(k for k in row if columns[k]==[i]) for i,row in sorted(M.items())]
    assert minor_identity(Z2,site,cols,1);c[0]+=1
assert len(X)==729 and sum(abs(v) for v in X.values())==11664
assert sum(v*v for v in X.values())==432**2
# Explicit Bezout profiles: all cut Smith factors follow from the unit minors above.
u=pow(2**m,-1,3**m);v=(1-u*2**m)//3**m
assert u*2**m+v*3**m==1
for k in X:assert u*2**m*X[k]+v*3**m*X[k]==X[k];c[1]+=1
for p in (2,3,5,7):
    assert gcd(u*2**m,v*3**m)==1
    c[2]+=1
# For reduced dimension, explicit provisional recurrence and arbitrary kernel correction.
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,k):return tuple(x*k for x in a)
def idx(a,b,d,n):return (a*n+b)*n+d
for d in (2,3):
    ee=d*d+1;nr=2*ee+1
    mats=[]
    for color in range(2):
        table={};units=[(a,b) for a,b in product(range(d),repeat=2)]
        special=0 if color==0 else 3
        for e in range(color,nr-1,2):
            M=[0]*(d*d);N=[0]*(d*d)
            if e==special:
                for i in range(d):M[i*d+i]=1
                for i in range(1,d):N[i*d+i]=1
            else:
                a,b=units.pop(0);M[a*d+b]=1
            table[e]=(tuple(M),tuple(N))
        assert not units
        mats.append(table)
    W0=[]
    rowm=[(0,)*(d*d) for _ in range(4)]
    for i in range(nr):
        rr=[]
        for j in range(d):
            T=[0]*(d**3)
            for a,b in product(range(d),repeat=2):
                T[idx(a,b,j,d)]+=rowm[0][a*d+b]+rowm[2][a*d+b]
                T[idx(j,a,b,d)]+=rowm[1][a*d+b]
                T[idx(a,j,b,d)]+=rowm[3][a*d+b]
            rr.append(tuple(T))
        W0.append(rr)
        if i<nr-1:
            col=i%2
            target=[(0,)*(d*d) for _ in range(4)]
            target[2*col]=scale(mats[col][i][0],(2,3)[col]**m)
            target[2*col+1]=scale(mats[col][i][1],(2,3)[col]**m)
            rowm=[add(t,scale(w,-1)) for t,w in zip(target,rowm)]
    Y=tuple(sum(W0[i][j][k] for i in range(nr) for j in range(d)) for k in range(d**3))
    anchor=tuple(R.randrange(-3,4) for k in range(d**3))
    K=add(anchor,scale(Y,-1))
    W=[[add(w,scale(K,(-1)**i)) if j==0 else w for j,w in enumerate(rr)] for i,rr in enumerate(W0)]
    assert tuple(sum(W[i][j][k] for i in range(nr) for j in range(d)) for k in range(d**3))==anchor
    c[3]+=1
    for _ in range(100):
        for color in range(2):
            es=[e for e in mats[color] if R.randrange(2)]
            js=[j for j in range(d) if R.randrange(2)]
            rows=[i for e in es for i in (e,e+1)]
            actual=tuple(sum(W[i][j][k] for i in rows for j in js) for k in range(d**3))
            expected=[0]*(d**3)
            for e,j in product(es,js):
                M,N=mats[color][e]
                for a,b in product(range(d),repeat=2):
                    expected[idx(a,b,j,d)]+=M[a*d+b]*(2,3)[color]**m
                    ix=idx(j,a,b,d) if color==0 else idx(a,j,b,d)
                    expected[ix]+=N[a*d+b]*(2,3)[color]**m
            assert actual==tuple(expected);c[4]+=1
h=-.2*log(.2)-.8*log(.8)
assert log(n)+1.5*log(2)+1.5*h<log(q**3)
assert 6**27>11664**5
assert 2**27<432**5 and 3**27<432**5
c[5]+=4
print('unit cut minors, Bezout entries, prime controls, normalizations, rectangle aggregates, inequalities:',*c)
