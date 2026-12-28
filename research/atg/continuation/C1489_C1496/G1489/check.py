from itertools import product
from math import comb,prod
from collections import defaultdict
from random import Random
R=Random(1489);c=[0,0,0,0,0]
# Compressed duplicate-sector diagonal entries (actual root weights).
m=14
W=[(0,3**m),(4-2**m,9-3**m),(1,0),(2**m-1,0)]
X=(sum(w[0] for w in W),sum(w[1] for w in W))
U=tuple(W[0][i]+W[2][i] for i in range(2));V=tuple(X[i]-U[i] for i in range(2))
assert X==(4,9) and U==(1,3**m)
assert 2*sum(z!=0 for w in W for z in w)==10
assert 2*sum(any(w[i]%2 for w in W) for i in range(2))==4
assert 2*sum(z%2 for z in X)==2
def vp(x,p):
    if not x:return 10**9
    n=0
    while x%p==0:x//=p;n+=1
    return n
for n in range(1,8):
    for kap in range(0,2*n+2):
        a=[prod(X[i] for i in t) for t in product((0,1),repeat=n)]
        assert 2**n*sum(vp(v,2)<kap+1 for v in a)==2**n*sum(comb(n,j) for j in range(n+1) if 2*j<kap+1)
        c[0]+=1
    for h in range(1,n+1):
        rank=0
        for j in range(n+1):
            # j Q positions: U forced there; sum choices on P positions
            parity=sum(comb(n-j,k) for k in range(n-j+1) if j+k>=h)%2
            if j==h-1:assert parity==1
            rank+=2**n*comb(n,j)*parity
            c[1]+=1
        assert rank>=2**n*comb(n,h-1)
        c[2]+=1
# Type routing of arbitrary signed scalar weights: exact first-failed premise identity.
for r in range(1,6):
    for _ in range(50):
        k=3
        weights=[R.randrange(-5,6) for i in range(r)]
        fails=[R.randrange(k) for i in range(r)]
        T=[sum(w for w,j in zip(weights,fails) if i==j) for i in range(k)]
        for n in range(1,5):
            routed=defaultdict(int);type_sum=defaultdict(int)
            for seq in product(range(r),repeat=n):
                typ=tuple(sum(fails[i]==j for i in seq) for j in range(k))
                selected=next(j for j,x in enumerate(typ) if x)
                val=prod(weights[i] for i in seq)
                routed[selected]+=val;type_sum[typ]+=val
            expected=defaultdict(int)
            for typ,v in type_sum.items():
                seqs=[w for w in product(range(k),repeat=n) if tuple(w.count(j) for j in range(k))==typ]
                assert v==sum(prod(T[j] for j in w) for w in seqs)
                selected=next(j for j,x in enumerate(typ) if x)
                expected[selected]+=v
            assert dict(expected)==dict(routed)
            assert sum(routed.values())==sum(weights)**n
            c[3]+=1
# Abstract row-tag difference routing for arbitrary actual tuple functions.
for _ in range(500):
    r=R.randrange(1,6);arity=3;n=R.randrange(1,4)
    ws=[R.randrange(-4,5) for i in range(r)]
    args=[[R.randrange(3) for i in range(r)] for j in range(arity)]
    args2=[[R.randrange(3) for i in range(r)] for j in range(arity)]
    table={a:R.randrange(4) for a in product(range(3),repeat=arity)}
    for seq in product(range(r),repeat=n):
        wt=prod(ws[i] for i in seq)
        a=[tuple(v[i] for i in seq) for v in args]
        b=[tuple(v[i] for i in seq) for v in args2]
        out=tuple(table[tuple(v[k] for v in a)] for k in range(n))
        out2=tuple(table[tuple(v[k] for v in b)] for k in range(n))
        if out==out2:continue
        idx=next(i for i in range(arity) if a[i]!=b[i])
        d=defaultdict(int)
        if any(a[idx]):d[a[idx]]+=wt
        if any(b[idx]):d[b[idx]]-=wt
        if wt:
            src=next(z for z,w in d.items() if w)
            sign=d[src]//wt
            assert sign in (-1,1)
            mapped=defaultdict(int)
            if any(out):mapped[out]+=sign*d[src]
            if any(out2):mapped[out2]-=sign*d[src]
            assert mapped[out]==(wt if any(out) else 0)
            assert mapped[out2]==(-wt if any(out2) else 0)
        c[4]+=1
print('denominator rank profiles, threshold patterns, threshold lower, type residual routes, tuple operator routes:',*c)
