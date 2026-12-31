"""Finite mathematical controls for literal PA stage payment and proposed
reverse watchdog arithmetic. Not physical watchdog code or O simulation.
"""
from itertools import product
comparisons=steps=thresholds=stage_checks=0
for m in range(2,16):
 for x in range(201):
  q=x
  for h in range(1,9):
   prev=q
   q,r=divmod(q,m)
   assert prev==m*q+r and 0<=r<m
   steps+=1
   for y in (0,1,2,3,q,q+1,q+2):
    assert (q<y)==(prev<m*y)
    assert (q<y)==(x<m**h*y)
    comparisons+=2
   # Watchdog starts at s=x+2, cap m^h+1.
   assert (q==0)==(x+2<=m**h+1)
   thresholds+=1
for n,e,d in product(range(31),range(31),range(1,11)):
 h=1+e+d
 s=(n+2)**h
 assert e<s and (n+2)**d<=s
 stage_checks+=1
print("iterated floor division rows",steps,"exact quotient comparisons",comparisons,
      "watchdog threshold controls",thresholds,"stage code/time admission",stage_checks)
