from fractions import Fraction as Q
from itertools import product
from random import Random
# Use L=ceil(log2(d+4)) as scale; k~floor(log2 L).
# Check recurrence majorants via exact manageable integer arithmetic.
checks=0
for L in range(2,33):
    k=max(1,(L-1).bit_length()-1)
    C=5; Cp=20
    for r in range(1,4):
        b=3*L
        for i in range(1,r+1):
            b=C*(1+b+L)**(k+1)
            # Exponent bound uses (Cp L)^((k+2)^(i+1)); compare bit length
            # lower bound for right hand side without huge exponentiation.
            e=(k+2)**(i+1)
            assert b.bit_length()-1 < e*((Cp*L).bit_length()-1)
            checks+=1
print('exact recurrence majorants',checks)
# Check asymptotic log-log rate decreases after finite length for every fixed r.
checks=0
for r in range(1,10):
    # log2(d) approximated by 2^u; growth bound (u+2)^(r+2) versus 2^u.
    for u in (1000,1100,1200):
        assert (u+2)**(r+2)<2**(u//2)
        checks+=1
print('asymptotic log-log scale controls',checks)
# Adversarial additive errors: choose lower estimate side in ties; probability
# certificate survives every next conditional fixing when positive.
rng=Random(1606); ncases=0; nsteps=0
for _ in range(800):
    m=rng.randrange(1,9); y=[rng.randrange(2) for _ in range(2**m)]
    d=Q(sum(y),len(y))
    if not d:continue
    err=d/(4*(m+1))
    now=d
    for i in range(m):
        mid=len(y)//2
        parts=[y[:mid],y[mid:]]
        p=[Q(sum(z),len(z)) for z in parts]
        a=[z+rng.choice((-1,0,1))*err for z in p]
        j=int(a[1]>a[0]); y=parts[j]
        assert p[j]>=now-2*err
        now=p[j];nsteps+=1
    assert now>=d/2 and y==[1]
    ncases+=1
print('verified conditional estimates',ncases,'steps',nsteps)
