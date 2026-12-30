from itertools import product
from random import Random
R=Random(2548)
checks=0
# Exact finite menu outcomes with separate bounds and nested candidate sets.
for _ in range(192):
    E,D,T=R.randrange(1,7),R.randrange(1,6),R.randrange(1,5)
    E1,D1,T1=E+2,D+1,T+2
    f=[[ (R.randrange(4),R.randrange(2)) for _ in range(R.randrange(3))]
        for _ in range(R.randrange(4))]
    width=max([i+1 for c in f for i,s in c]+[0])
    def ver(form,w):return len(w)==width and all(any(w[i]==s for i,s in c) for c in form)
    outputs={(e,d,t):tuple(R.randrange(2) for _ in range(R.randrange(6))) for e in range(E1+1) for d in range(1,D1+1) for t in range(T1+1)}
    old=any(ver(f,outputs[e,d,t]) for e in range(E+1) for d in range(1,D+1) for t in range(T+1))
    bigger=any(ver(f,outputs[e,d,t]) for e in range(E1+1) for d in range(1,D1+1) for t in range(T1+1))
    pad=any(ver(f*(t+1),outputs[e,d,t]) for e in range(E+1) for d in range(1,D+1) for t in range(T+1))
    assert old==pad
    assert not old or bigger
    checks+=(E+1)*D*(T+1)
print("Actual padded separate-menu monotonicity checks:",checks)
checks=0
for n in range(32):
  for a in range(1,17):
    B=n+2
    assert (B**a+1)**2*a<=B**(3*a+2)
    assert (B**a+1)*(B+1)*a<=B**(2*a+3)
    checks+=2
print("Log advice and canonical menu count checks:",checks)
checks=0
# Abstract admission diagonal arithmetic, not an actual hypothetical R.
for d in range(20,120):
    # A wrapper of C(log d+1)^2 bits fits H(d); compare bit lengths only.
    c=3
    wrapperBits=c*d.bit_length()**2
    nBits=(1<<d)+1
    assert wrapperBits<nBits
    for C in range(1,6):
        if d>=4*C:
            r=d//(2*C)
            # simulation factors <=B^{2C+C*r}, so paid exponent <=d
            assert 2*C+C*r<=d
            checks+=1
print("Paid output-relative admission scale checks:",checks)
