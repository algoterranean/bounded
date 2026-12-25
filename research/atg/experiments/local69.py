"""Small deterministic controls from the edition 14 reports. No asymptotic conclusions."""


# G67
from itertools import product
c=0
for s in (1,2):
    for k in range(1,1<<(1<<s)):
        pts=[x for x in range(1<<s) if k>>x&1]
        d=(2*len(pts)-1).bit_length()
        for v in pts:
            cnt=0
            for R in product(range(1<<(s+1)),repeat=d):
                a=[x for x in pts if all(((r&((1<<s)|x)).bit_count()%2)==0 for r in R)]
                cnt+=a==[v]
            assert 8*len(pts)*cnt >= (1<<(d*(s+1)))
            c+=1
print(c)


# E67
from itertools import product
from fractions import Fraction as F

def verify(a):
    n = sum(a)
    slots = []
    def rec(w, l, r):
        if len(w)==1:
            if w[0]:
                assert r-l>=F(1,2*n)
                slots.append(int(2*n*l))
            return
        if not sum(w): return
        t=len(w)//2
        x,y=101*sum(w[:t]),99*sum(w[t:])
        p=l+(r-l)*F(x,x+y)
        rec(w[:t],l,p)
        rec(w[t:],p,r)
    rec(a,F(0),F(1))
    assert slots==sorted(set(slots))
    assert not slots or max(slots)<2*n

for a in product(range(2),repeat=8): verify(a)
M=list(product(range(3),repeat=3))
def mul(x,y): return tuple(x[y[i]] for i in range(3))
tests=0
for c in M:
    if len(set(c))==3: continue
    tab={}
    for x,y in product(M,repeat=2):
        i,j=mul(x,c),mul(c,y)
        z=mul(i,y)
        assert tab.setdefault((i,j),z)==z
        tests+=1
print(2**8, tests)


# R67
from itertools import product, combinations
def mul(x,y):
    z=0
    for _ in range(4):
        if y&1: z ^= x
        y >>= 1
        x = (x<<1) ^ (19 if x&8 else 0)
    return z
def ev(p,x):
    v=0
    for j in reversed(range(4)):
        v=mul(v,x)^((p>>j)&1)
    return v
small=16
for p,q in combinations(range(1,16),2):
    off=sum(mul(ev(p,x),ev(q,mul(x,x)))!=mul(ev(q,x),ev(p,mul(x,x))) for x in range(16))
    assert off>0
    small=min(small,off)
flats=set()
for p,q in combinations(range(1,16),2):
    for v in range(16):
        flats.add(sum(1<<(v^u) for u in (0,p,q,p^q)))
least=min(x.bit_count() for x in range(1<<16) if all(x&f for f in flats))
print('R67',small,len(flats),least)


# X68
from itertools import product
def ancestors(par, v):
    s = {v}
    while v:
        v=par[v]
        s.add(v)
    return s
checked=0
for n in range(1,9):
    for p in product(*(range(j) for j in range(1,n+1))):
        par=(0,)+p
        if any(par[j]<par[k]<j<k for j in range(1,n+1) for k in range(j+1,n+1)):
            continue
        for v in range(1,n+1):
            assert ancestors(par,v) == {u for u in range(v+1) if not any(par[j]<u for j in range(u+1,v+1))}
        checked+=1
print("DFS",checked)


# L68
from itertools import combinations
trials = 0
for k in range(1,6):
    for v in combinations(range(16),k):
        s = 2+4*k*(k-1)//2
        assert any(len({x % d for x in v}) == k for d in range(1,2*s+1))
        trials += 1
print(trials)


# A69
from itertools import product
total=0
for M in product(range(16),repeat=4):
    A=[15]
    m=15
    for j in range(1,4):
        B=[x&y for x,y in product(A,M)]
        b=min(B,key=int.bit_count)
        if 2*b.bit_count()>=m.bit_count():
            assert all(2*(m&y).bit_count()>=m.bit_count() for y in M)
            break
        m,A=b,B
    else:
        assert m==0
    total+=1
print('intersections', total)


# D69
from itertools import product
count=0
for scores in product(range(4), repeat=3):
    if 3 not in scores: continue
    tables=range(3)
    for flags in product((0,1),repeat=9):
        def miss(i,j,s):
            return scores[i]<s and (scores[j]>=s+1 or flags[3*i+j])
        def covers(S,s):
            return all(any(not miss(i,j,s) for i in S) for j in tables)
        for masks in product(range(1,8),repeat=2):
            A,B=[[i for i in tables if x>>i&1] for x in masks]
            if covers(A,1) and covers(B,2):
                valid=[i for i in A if not any(miss(i,j,1) for j in B)]
                assert valid and all(scores[i]>=1 for i in valid)
                count+=1
print('D69', count)


# Z69
from itertools import product
cnt=0
for masks in product(range(4),repeat=3):
    paths=(0,1,2)
    def reply(prefix):
        mask=masks[0 if not prefix else 2 if prefix[0]==2 else 1]
        return 1 if mask&1 else 2 if mask&2 else 0
    actual=(reply([]),)
    actual+=(reply(actual),)
    for junk in product(paths,repeat=2):
        def approximant(prefix):
            if tuple(prefix)==actual[:len(prefix)]: return reply(prefix)
            return junk[0 if prefix[0]<actual[0] else 1]
        survivors=[w for w in product(paths,repeat=2)
                   if all(approximant(w[:i])==w[i] for i in range(2))]
        assert survivors==[actual]
        cnt+=1
print("true prefixes",cnt)


# X70
from itertools import product
count = 0
for r in range(1,9):
    for g in range(-1,r+1):
        n = 2*r+g
        d = g+2
        t = n//d
        t -= 1-(t%2)
        for x in product(range(2),repeat=t):
            ones = d*sum(x)+(n-d*t)//2
            assert (ones>=r)==(sum(x)>t//2)
            assert (n-ones>=r)==(sum(x)<=t//2)
            count += 1
print('forced',count)
cnt=0
for scores in product(range(4), repeat=3):
    if 3 not in scores: continue
    for f in product((0,1),repeat=9):
        def hit(i,j,s):
            return scores[i]<s and (scores[j]>=s+1 or f[3*i+j])
        for mask in range(1,8):
            A=[i for i in range(3) if mask>>i&1]
            if all(any(not hit(i,j,2) for i in A) for j in range(3)):
                B=[i for i in A if not any(hit(i,j,1) for j in A)]
                assert B and all(scores[i]>=1 for i in B)
                cnt+=1
print('cover',cnt)

# PI-93. All 3x3 service matrices consistent with the set of positives.
from itertools import product
checks=0
for m in product(range(8),repeat=3):
    served=m[0]|m[1]|m[2]
    for positive in range(8):
        if served & ~positive:
            continue
        pure=served==7 or bool(positive & ~served)
        if any(positive==row and not (positive>>i)&1 for i,row in enumerate(m)):
            assert not pure
        for subset in range(8):
            marked=[i for i in range(3) if subset>>i&1]
            cover=all(any(m[i]>>j&1 for i in marked) for j in range(3))
            hit=not subset&~served and all(subset&~row for row in m)
            if hit:
                assert all(positive&~row for row in m)
            if cover:
                assert positive==7
            assert cover or hit or served!=7 or subset!=7
            checks+=1
print("unary",checks)
