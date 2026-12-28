#!/usr/bin/env python3
from itertools import product
# For a monotone U...U V...V tuple, each disjunction has exactly
# its unique tautological boundary; verify fixed coordinate condition.
boundaries=0
for m in range(3,25):
  for b in range(1,m):
    # u_i iff i <= b (1-indexed)
    u=lambda i: i<=b
    a=[not u(1)]
    for i in range(1,m):
      a.append(u(i) and not u(i+1))
    a.append(u(m))
    assert [i for i,v in enumerate(a) if v]==[b]
    boundaries+=1
# Interval restriction supplies a fixed side witness and leaves gap live.
intervals=0
for m in range(4,25):
  for l in range(1,m):
    for r in range(l,m):
      for i in range(m+1):
        if i<l:
          assert all(i==0 or i+1<=b for b in range(l,r+1))
        elif i>r:
          assert all(i==m or i>b for b in range(l,r+1))
        else:
          left=list(range(l,i))
          right=list(range(i+1,r+1))
          if len(left)>=len(right):
            assert all(i>b for b in left)
          else:
            assert all(i+1<=b for b in right)
          assert max(len(left),len(right))>=(r-l)//2
        intervals+=1
# Joint-query gadget truth table and independent refutations.
gadgets=0
for A,G in product((False,True),repeat=2):
  beta=A or not G
  assert beta or ((not A) and G)
  assert not (beta and G) or A
  assert G or beta
  gadgets+=1
print(f'{boundaries} unique-gap controls; {intervals} side-restriction controls; {gadgets} joint-query truth controls')
