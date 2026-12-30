"""Exact marked raw syntax and independent block witness controls; no OWF test."""
from random import Random
from itertools import product,accumulate
R=Random(1379)

def raw(f):
    z=[]
    for c in f:
        z += [0,0,0]
        for j,p in c:
            z += [0,1,0 if p else 1]+[1,0,0]*(1+j)+[1,0,1]
        z += [0,0,1]
    return z+[1]

def parse(z):
    i=0; f=[]
    while z[i:]!=[1]:
        assert z[i:i+3]==[0,0,0]; i+=3; c=[]
        while z[i:i+3]!=[0,0,1]:
            assert z[i:i+2]==[0,1]; p=not z[i+2]; i+=3;j=0
            while z[i:i+3]==[1,0,0]:j+=1;i+=3
            assert j>0 and z[i:i+3]==[1,0,1];i+=3;c.append((j-1,p))
        i+=3;f.append(c)
    return f

def width(f):return max((j+1 for c in f for j,p in c),default=0)
def verify(z,a):
    f=parse(z)
    return bool(a) and a[-1]==1 and len(a)-1==width(f) and all(any(bool(a[j])==p for j,p in c) for c in f)

def outer(v):return [[u*w for w in v] for u in v]
checks=0;matrix_checks=0;minarity_checks=0
for k in range(2,6):
    for _ in range(16):
        fs=[]
        for i in range(k):
            w=R.randrange(1,4)
            fs.append([[(w-1,True),(w-1,False)]]+[[(R.randrange(w),bool(R.randrange(2))) for _ in range(R.randrange(1,4))] for _ in range(R.randrange(3))])
        sizes=[width(f) for f in fs];offsets=[0]+list(accumulate(sizes));Y=[]
        for f,o in zip(fs,offsets):Y += [[(j+o,p) for j,p in c] for c in f]
        assert parse(raw(Y))==Y and width(Y)==offsets[-1]
        for a in product((0,1),repeat=offsets[-1]):
            parts=[a[l:r] for l,r in zip(offsets,offsets[1:])]
            assert verify(raw(Y),list(a)+[1])==all(verify(raw(f),list(b)+[1]) for f,b in zip(fs,parts));checks+=1
            X=outer([1]+list(a))
            for l,r,b in zip(offsets,offsets[1:],parts):
                ids=[0]+list(range(l+1,r+1))
                assert [[X[i][j] for j in ids] for i in ids]==outer([1]+list(b));matrix_checks+=1
        allinds=set(range(k))
        for Tmask in range((1<<k)-1):
            T={i for i in allinds if Tmask>>i&1}
            obstructions=[]
            for Smask in range(1<<k):
                S={i for i in allinds if Smask>>i&1}
                if S|T==allinds:obstructions.append(len(S))
                minarity_checks+=1
            assert min(obstructions)==k-len(T)
print(f'exact marked conjunction witness controls={checks}; normalized rank-one block projections={matrix_checks}; finite subset threshold controls={minarity_checks}')
