from itertools import product
from fractions import Fraction
m=7
count=0
for I,J in product(range(1<<m),repeat=2):
    # For a valid J witness index in J, same-index injection valid I iff J subset I
    assert all(not (J>>j&1) or (I>>j&1) for j in range(m)) == ((J&~I)==0)
    # random planted index event counting
    diff=(J&~I).bit_count()
    per=sum(bool(J>>j&1 and not (I>>j&1)) for j in range(m))
    assert per==diff
    if diff: assert Fraction(per,m)>=Fraction(1,m)
    count+=1
# canonical strict masks
splits=0
for I in range(1<<m):
    for j in range(m):
        if not (I>>j&1):
            J=I|(1<<j)
            assert (I&~J)==0 and (J&~I)!=0
            splits+=1
# data-dependent masks on each possible sample; planted index remains independent
pool=range(3)
s=0; event_mass=Fraction(0)
bad=0
for p in product(pool, repeat=4):
    I=sum(1<<i for i,x in enumerate(p) if x==0)
    J=sum(1<<i for i,x in enumerate(p) if x!=1)
    guard=(sum(p)%2==0)
    E=guard and bool(J&~I)
    bad+=E
    event_mass+=Fraction(sum(guard and bool((J&~I)>>j&1) for j in range(4)),4)
    s+=1
assert event_mass>=Fraction(bad,4)
print("mask pairs",count,"strict split controls",splits,"dependent-mask samples",s)
print("dependent-mask planted event mass",event_mass,"noncontainment count",bad)
# quadratic signed bias exact under every linear perturbation
bias_controls=0
for ell in product([0,1],repeat=4):
    counts=[0,0]
    for x in product([0,1],repeat=4):
        val=(x[0]*x[1]+x[2]*x[3]+sum(a*b for a,b in zip(ell,x)))%2
        counts[val]+=1
    assert sorted(counts)==[6,10]
    bias_controls+=1
assert 32*5**8 < 8**8
# pair-xor planted marginal: every fixed u leaves each row uniform
pair=0
for u in range(16):
    r1=list(range(16));r2=[x^u for x in r1]
    assert sorted(r2)==r1
    pair+=1
# actual coordinate-span support membership and singleton lifts
span=0
for I,J in product(range(1<<m),repeat=2):
    vi={a for a in range(1,1<<m) if a&~I==0}
    vj={a for a in range(1,1<<m) if a&~J==0}
    assert (vj<=vi)==((J&~I)==0)
    assert all((1<<j in vi)==bool(I>>j&1) for j in range(m))
    span+=1
print("quadratic linear perturbations",bias_controls,"uniform xor marginals",pair,"span masks",span)
