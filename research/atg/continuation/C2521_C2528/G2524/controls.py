from random import Random
from itertools import product
R=Random(2524)
checks=0
# Squaring relation across threshold seeds, carried one extra H level
# using exact first level and symbolic monotonicity thereafter.
for b in range(2,12):
    H=lambda c:1<<(1<<c)
    x=H(b); y=H(b+1)
    assert y==x*x
    for C in range(1,16):
        if 2*C<=x:
            # avoid materializing 2^y, check exponent bound exactly
            assert C*(x+2)<=y
            checks+=1
print("Tower polynomial-bit slack checks:",checks)

checks=0
# Exact one-more-grade k=1 bound at concrete small a:
# target source exponent a'≤H(a−1), source exponent H(a)
for a in range(3,10):
    x=1<<(1<<(a-1)); y=x*x
    for aa in (a,a+1,x//2,x):
        for C in range(1,16):
            if 2*C<=x:
                assert aa<=x
                assert C*(aa+2)<=y
                checks+=1
print("One extra grade exact exponent checks:",checks)

checks=0
# Actual truth table finite menu and query bounds, not an assumption of D.
for s in range(1,8):
  for L,U in [(2,8),(4,16),(8,24)]:
    h=lambda n: s+(n-L)//4
    bound=lambda n: 2*n+1
    cap=bound(U)
    for _ in range(32):
      menu=[[bool(R.randrange(3)) for j in range(cap+1)] for i in range(h(U)+1)]
      # Plant same one correct candidate on some controls.
      if R.randrange(2)==0: menu[R.randrange(s+1)]=[True]*(cap+1)
      good=[i for i in range(s+1) if all(menu[i])]
      hard=[]
      for n in range(L,U+1):
        candidates=[i for i in range(h(n)+1) if all(menu[i][:bound(n)+1])]
        if good:
          assert set(good)<=set(candidates)
        if not candidates: hard.append(n)
        checks+=1
      if hard: assert not good
print("Finite whole-interval menu admission checks:",checks)
