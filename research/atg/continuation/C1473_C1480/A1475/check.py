from itertools import combinations,product
from math import comb
controls=0
for m in range(1,5):
 for a in range(1<<m):
  for b in range(1<<m):
   A={i for i in range(m) if a>>i&1};B={i for i in range(m) if b>>i&1}
   for N in range(1,5):
    rows=list(product(range(m),repeat=N))
    entries=[int(all(i in A for i in row))-int(all(i in B for i in row)) for row in rows]
    count=sum(v!=0 for v in entries)
    assert count==len(A)**N+len(B)**N-2*len(A&B)**N
    for modulus in (2,3,4,8,9,25):
     assert sum(v%modulus!=0 for v in entries)==count
    controls+=1
# Actual finite candidate menu incidence (abstract acceptance by subset membership)
J=list(combinations(range(3),2))
b=[int(0 in j) for j in J];c=[int(1 in j) for j in J];h=[x*y for x,y in zip(b,c)]
majority=0;orr=0
for N in range(1,12,2):
 D=3**N
 tail=sum(comb(N,j)*2**j for j in range((N-1)//2+1))
 for t,sense in ((b,0),(c,0),(h,1)):
  n=sum(int(sum(t[i] for i in row)>N/2)==sense for row in product(range(3),repeat=N))
  assert n==tail
  majority+=1
 for t,k in ((b,1),(list(map(lambda x:1-x,b)),2)):
  n=sum(not any(t[i] for i in row) for row in product(range(3),repeat=N))
  assert n==k**N
  orr+=1
print(controls,'difference-of-power controls;',majority,'majority controls;',orr,'OR controls')
