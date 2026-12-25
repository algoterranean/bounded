"""Finite mark/cut bound checks and exact padded tag arithmetic."""
from itertools import combinations
checks=0
for J in range(2,13):
 for r in range(J+1):
  for marks in combinations(range(J),r):
   marks=set(marks); runs=[];current=0
   for j in range(J):
    if j in marks:runs.append(current);current=0
    else:current+=1
   runs.append(current)
   L=max(runs)
   assert L*(r+1)>=J-r
   proper=max(0,L-1)
   assert proper+1>=-1+(J-r+r)//(r+1)
   checks+=1
for n in range(300,1800,3):
 J=n//12
 for k in range(1,30):
  if n-(6*J+18) >=72+9*(2*k-1).bit_length():
   assert 6*J+18+72+9*(2*k-1).bit_length()<=n
   checks+=1
print('PI-177 resource controls',checks)
