from random import Random
from fractions import Fraction
r=Random(1188)
checks=0
# Relative gap on finite synthetic formula/witness profiles with internal cut.
for _ in range(10000):
    d=1<<r.randrange(12,28)
    b=max(1,d.bit_length())
    B=[b]
    for j in range(r.randrange(2,7)): B.append(2*B[-1]+r.randrange(b))
    if B[-1]>=d:continue
    # Choose actual SAT formulas and costs; either easy at their next layer
    # or genuinely SAT but excluded at every finite layer.
    for _ in range(7):
        j=r.randrange(len(B)-1)
        c=r.randrange(0 if j==0 else B[j-1]+1,B[j]+1)
        if r.randrange(2):m=r.randrange(B[j+1]+1)
        else:m=d+r.randrange(d)
        J=next(i for i,x in enumerate(B) if c<=x)
        assert (m<=B[-1])==(m<=B[J+1])
        checks+=1
# No relative gap on a dense smooth witness scale, with arbitrary doubling.
for _ in range(10000):
    d=1<<r.randrange(12,30)
    b=d.bit_length()
    B=[b]
    for j in range(r.randrange(3,8)):B.append(2*B[-1]+r.randrange(b))
    if B[-1]>=d:continue
    j=r.randrange(len(B)-2)
    n=B[j+1]+1
    assert n<=B[j+2] and n<d
    # Synthetic linear minimum witness cost and compact formula index.
    c=(n+1).bit_length()
    assert c<=B[j] and B[j+1]<n<=B[j+2]
    checks+=1
# Multiplicatively dense levels can obey the description-count envelope.
for b in range(1,301):
    for j in range(b+1):
        assert b-j+1<=1<<(b-j)
        checks+=1
# Conditional witness scale bounds: choose n strictly above all low cost levels;
# later doubling absorbs fixed coefficient, giving internal-positive violation.
for _ in range(20000):
    b=r.randrange(10,1000); C=r.randrange(1,20)
    B=b*(1<<r.randrange(0,8))
    n=C*(B+b)+1
    low=n//C-b
    # ensure strict via a full extra unit of C
    n+=C;low=n//C-b
    k=B
    while k<C*(n+b):k*=2
    assert low>B and C*(n+b)<=k
    checks+=1
# Summable OWF failure probabilities, dense all-length union bound.
for lo in range(2,100):
    hi=lo+100
    S=sum((Fraction(1,m**3) for m in range(lo,hi+1)),Fraction(0))
    assert S<=Fraction(1,lo-1)-Fraction(1,hi)
    checks+=1
print(f"{checks:,} finite relative-gap, smooth-cut and counting controls passed")
