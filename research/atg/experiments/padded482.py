"""Synthetic same-raw-input bounded-list controls; no actual native coverage claim."""
import random,itertools
rng=random.Random(482); pairs=0;covered=0;short=0
def cap(m):return (m+2).bit_length()-1
def passed(codes,n,a,j):
 m=max(n,j);B=(m+2)**a
 return {i for i,(size,time,verified) in enumerate(codes) if size<=cap(m) and time<=B and verified}
for q in range(600):
 n=rng.randrange(0,15);codes=[(rng.randrange(1,9),rng.randrange(1,1500),rng.randrange(3)!=0) for _ in range(rng.randrange(1,25))]
 for a,j in itertools.product(range(1,4),[1,2,4,8,16,32,64]):
  A=passed(codes,n,a,j)
  for aa,jj in itertools.product(range(a,4),[x for x in [1,2,4,8,16,32,64] if x>=j]):
   B=passed(codes,n,aa,jj)
   assert A<=B;pairs+=1
  if A:covered+=1
 # Every fixed genuinely completing candidate admitted by some larger diagonal pair.
 for size,time,v in codes:
  if not v:continue
  k=max(1,2**size,time.bit_length())
  assert cap(max(n,k))>=size and (max(n,k)+2)**k>=time
  assert passed([(size,time,v)],n,k,k)=={0}
  if size>cap(n):short+=1
# A fixed short legal raw input can never admit a long meta-code under exact-length list,
# even by raising only the clock exponent. Padding fixes code inclusion without altering raw input.
codes=[(5,18,True)]
assert all(not passed(codes,1,a,1) for a in range(1,9))
assert passed(codes,1,1,32)=={0}
# Finite family: coverage by a disjunction equivalent to coverage by its maximum rectangle
# when adding that max rectangle to the family (the direction needed in compactness).
checks=0
for t in range(100):
 family=[(rng.randrange(1,5),rng.randrange(1,100)) for _ in range(8)]
 a,j=max(x[0] for x in family),max(x[1] for x in family)
 codes=[(rng.randrange(1,8),rng.randrange(1,1000),bool(rng.randrange(2))) for _ in range(20)]
 for n in range(8):
  sets=[passed(codes,n,x,y) for x,y in family]
  top=passed(codes,n,a,j)
  assert all(S<=top for S in sets)
  assert not top or min(top) in top
  checks+=1
print('PI203 padded clocks',pairs,'nested-budget comparisons',covered,'passing menus',short,'short code-inclusion repairs',checks,'finite maximum checks')
