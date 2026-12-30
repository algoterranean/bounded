"""Independent Boolean down-set interpolation and mass audit."""
from itertools import product
from random import Random
rng=Random(12324)
def zeta(a,m,p,reverse=False):
    a=a[:]
    for i in range(m):
        for S in range(1<<m):
            if S>>i&1:
                a[S]=(a[S]+(-1 if reverse else 1)*a[S^(1<<i)])%p
    return a
checks=mass=0
# Exhaust all degree <=2 functions over F2 on 3-bit and 4-bit coordinates.
for m,d in ((3,1),(3,2),(4,1),(4,2)):
    allowed=[i for i in range(1<<m) if i.bit_count()<=d]
    for v in product((0,1),repeat=len(allowed)):
        a=[0]*(1<<m)
        for i,x in zip(allowed,v):a[i]=x
        table=zeta(a,m,2);assert zeta(table,m,2,True)==a
        assert any(a)==any(table[i] for i in allowed)
        assert not any(a) or sum(bool(t) for t in table)>=2**(m-d)
        checks+=len(allowed);mass+=1
# Independently random 3-block degree profiles and primes, varied block limits.
families=0
for p in (2,3,5,7):
    for _ in range(35):
        sizes=[rng.randint(1,3) for _ in range(3)]
        grades=[rng.randint(0,s) for s in sizes]
        m=sum(sizes);d=sum(grades)
        def ok(x):
            for s,g in zip(sizes,grades):
                if (x&((1<<s)-1)).bit_count()>g:return False
                x>>=s
            return True
        allowed=[i for i in range(1<<m) if ok(i)]
        a=[rng.randrange(p) if i in allowed else 0 for i in range(1<<m)]
        table=zeta(a,m,p);assert zeta(table,m,p,True)==a
        assert any(a)==any(table[i] for i in allowed)
        assert not any(a) or sum(bool(t) for t in table)>=2**(m-d)
        checks+=len(allowed);mass+=1;families+=1
print('independent Boolean subset transforms coefficient checks',checks,'nonzero hitting/mass',mass,'random block families',families)
# Exact degree of point functions on each nonempty cube; tensor rank-one factor product
# across any fixed partition; explicit integer values (works over all fields).
point=0
for m in range(1,7):
    for y in range(1<<m):
        table=[int(i==y) for i in range(1<<m)]
        for p in (2,3,5):
            coeff=zeta(table,m,p,True)
            assert coeff[(1<<m)-1]!=0
            for i in range(1<<m):
                cut=m//2;low=(1<<cut)-1
                assert table[i]==int((i&low)==(y&low))*int(i>>cut==y>>cut)
            point+=1
print('independent point-function full degree/rank-one controls',point)
