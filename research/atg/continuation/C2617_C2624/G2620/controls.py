import sys,random,itertools
from pathlib import Path
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2585_C2592/G2588'))
from selector import raw,parse_raw
def bisect(A,lo,hi):
    while lo+1<hi:
        mid=(lo+hi)//2
        if A(mid):lo=mid
        else:hi=mid
    return lo
def locate(A,n):
    if not A(0):return 0
    lo=0;p=1
    while lo<n:
        hi=min(p,n)
        if not A(hi):return bisect(A,lo,hi)
        lo=hi;p*=2
    return n
def cap_locate(A,n,C):
    p=1<<C.bit_length()
    return min(C,locate(A,min(n,p)))
rng=random.Random(2620)
checks=trans=0
for _ in range(1200):
    n=rng.randrange(1,150)
    vals=[bool(rng.randrange(2)) for i in range(n+1)]
    A=lambda i:vals[i]
    v=locate(A,n)
    if A(0) and not A(n):
        assert v<n and A(v) and not A(v+1);trans+=1
    for c in [0,1,2,3,5,9,16,31,64,n+1]:
        assert min(c,v)==cap_locate(A,n,c);checks+=1
print('arbitrary nonmonotone locator',trans,'certified transitions',checks,'exact cap comparisons')
def num(w):return sum(b<<i for i,b in enumerate(w))
def bits(n):return bytes((n>>i)&1 for i in range(n.bit_length()))
def val(p,w):
    f=bits(p);a=bits(w)
    if not a or a[-1]!=1:return False
    try:F=parse_raw(f)
    except ValueError:return False
    a=a[:-1]
    return len(a)==max((abs(l) for c in F for l in c),default=0) and all(any((a[abs(l)-1]==1)==(l>0) for l in c) for c in F)
def base(p):return 1<<(p.bit_length()+1)
def tag(p,j):
    M=base(p)
    if j==2*M:return False
    return not val(p,j-M) if M<=j<2*M else True
def actual(p,i):
    if i==0 or i&(i-1):return True
    return tag(p,i.bit_length()-1)
def local(p,i):
    K=1<<(i.bit_length()+1)
    z=min(K,p)
    return True if z==K else actual(z,i)
def first_witness(F):
    p=num(raw(F));v=max((abs(l) for c in F for l in c),default=0)
    # Enumerate only actual concrete fixture's dense marked assignment bits.
    found=[w for w in range(1<<v,1<<(v+1)) if val(p,w)]
    return p,min(found) if found else None
small=[[],[frozenset()],[frozenset([1])],[frozenset([-1])],[frozenset([1]),frozenset([-1])]]
cases=pc=full=0
for F in small+[ [frozenset(rng.choice([-1,1])*rng.randint(1,3) for _ in range(rng.randrange(0,4))) for j in range(rng.randrange(1,5))] for _ in range(180)]:
    p,w=first_witness(F);M=base(p);j=2*M if w is None else M+w
    # Sparse dyadic exponent checks (actual predicate arithmetic branch), no
    # huge materialized i for general long CNFs.
    assert not tag(p,j) and tag(p,M-1)
    if w is not None:
        assert all(tag(p,M+k) for k in range(w))
        assert val(p,j-M)
    # All non-sentinel witnessed exponents precede sentinel.
    assert j<=2*M
    if p.bit_length()<=17:
        # Actual physical integer i at first false endpoint and its predecessor.
        i=1<<j
        assert not actual(p,i) and actual(p,i-1)
        assert actual(p,i)==local(p,i)
        assert actual(p,i-1)==local(p,i-1)
        pc+=4
        # Complete direct dyadic locator only for tiny raw cases.
        if p.bit_length()<=7:
            n=1<<(2*M)
            got=locate(lambda i:actual(p,i),n)
            assert got==i-1 and got.bit_length()==j;full+=1
    for i in range(50):
        assert local(p,i)==actual(p,i);checks+=1
    cases+=1
print('actual raw CNF witness/sentinel fixtures',cases,'physical giant-power endpoint checks',pc,'full tiny locators',full,'combined cap checks',checks)
