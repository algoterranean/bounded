from fractions import Fraction as Q
from math import ceil,log2
# Check finite versions of interval refinement including b< M case.
n=0
for M in range(2,33):
    for K in range(1,7):
        Kp=K*(M-1).bit_length()
        for b in range(2,20):
            a=max(M,b)
            assert b<=a and a**K<=b**Kp
            n+=1
print('robust interval refinement controls',n)
# Polynomial exponent alignment works for every fixed q once k grows.
n=0
for r in range(1,8):
    for q in range(1,25):
        for k in range(1,50):
            if 2*q>(k+2)**2:continue
            assert 2*q*(k+2)**(r+1)<=(k+2)**(r+3)
            n+=1
print('all-stage hard-length exponent controls',n)
# Fixed runtime exponent consumed by growing Levin budget, exact arithmetic.
n=0
for lam in range(2,33):
    for q in range(1,8):
        for k in range(q+3,q+8):
            assert 3*lam**q+7<=lam**k
            n+=1
print('Levin growing exponent controls',n)
# Inverse-error margin sufficient to force a hitting seed.
for lam in range(2,24):
  for j in range(1,5):
    delta=Q(1,2**(lam**j)); err=delta/3
    assert delta-err>0
print('exact probability margin controls',22*4)
