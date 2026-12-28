from itertools import product, combinations
from collections import Counter
from fractions import Fraction
from math import comb

def vals(mask,n):
    return tuple(j for j in range(n) if mask>>j&1)

def affine(seed,d,h,z):
    return sum((((row&z).bit_count()&1)^off)<<i for i,(row,off) in enumerate(seed))

# Exhaustively enumerate affine family on 4 labels, hash range 16.
n,d,h,Q=4,2,4,4
rows=tuple(product(range(1<<d),range(2)))
ranks=Counter(tuple(affine(seed,d,h,z) for z in range(n))
              for seed in product(rows,repeat=h))
total=sum(ranks.values())
assert total==4096
counts={}
isolation_checks=0
for a in range(1,1<<n):
 for b in range(1,1<<n):
  U=vals(a|b,n)
  A,B=vals(a,n),vals(b,n)
  prob=0
  for z in vals(a&b,n):
   good=sum(m for rank,m in ranks.items()
            if rank[z]==0 and all(rank[u]!=0 for u in U if u!=z))
   assert good*16*Q>=total
   isolation_checks+=1
  for rank,m in ranks.items():
   if min(A,key=lambda z:(rank[z],z))==min(B,key=lambda z:(rank[z],z)):prob+=m
  counts[a,b]=prob

# Exact step distribution for all graphs on three vertices with nonempty neighbors.
# If a cover of R vertices hits all lists, any R+1 distinct vertices have shared target
# and the affine transition has collision probability >=1/(16Q).
graph_checks=0
for N in product(range(1,8),repeat=3):
 for cover in range(1,8):
  R=cover.bit_count()
  if R>=3 or not all(mask&cover for mask in N): continue
  for tup in combinations(range(3),R+1):
   options=[p for p in combinations(tup,2) if N[p[0]]&N[p[1]]&cover]
   assert options
   for i,j in options:
    assert counts[N[i],N[j]]*16*Q>=total
   bad=0
   for rank,m in ranks.items():
    im=[min(vals(N[i],3),key=lambda z:(rank[z],z)) for i in tup]
    if len(set(im))==len(tup):bad+=m
    graph_checks+=1
   assert (total-bad)*16*Q>=total


# Exhaustive small dominance relation. For each k-set, designate a missing output.
# Greedy removal of covered vertices must terminate with all covered or stored.
selector_checks=0
for N,k in [(4,2),(4,3),(5,3)]:
 ys=list(combinations(range(N),k))
 for omitted in product(range(k),repeat=len(ys)):
  remaining=set(range(N));dom=[]
  loses={(tuple(y[j] for j in range(k) if j!=i),y[i]) for y,i in zip(ys,omitted)}
  while len(remaining)>=k:
   K=len(remaining)
   zz=list(combinations(sorted(remaining),k-1))
   Z=max(zz,key=lambda z:sum((z,x) in loses for x in remaining-set(z)))
   covered={x for x in remaining-set(Z) if (Z,x) in loses}
   assert k*len(covered)>=K-k+1
   dom.append(Z)
   remaining-=covered|set(Z)
  assert all(x in remaining or any(x in z or (z,x) in loses for z in dom) for x in range(N))
  selector_checks+=1

# Exact biased-oracle expectation for wrap-neighbor list generator (membership queries).
# Decoder is identity. n=3, mark prob=1/4. Check probability bounds, cover lower bound.
oracle_checks=0
Ebad=Fraction(0)
N=8;p=Fraction(1,4);mu=N*p;q=2
for mask in range(1<<N):
 W=set(vals(mask,N))
 bad=0;lists={}
 for w in W:
  L={w}|{v for v in ((w+1)%N,(w+2)%N) if v in W}
  lists[w]=L
  if len(L)>1:bad+=1
 weight=p**len(W)*(1-p)**(N-len(W))
 Ebad+=weight*bad
 good=len(W)-bad
 for cover in range(1<<N):
  S=set(vals(cover,N))
  if S<=W and all(S&L for L in lists.values()):
   assert len(S)>=good
  oracle_checks+=1
assert Ebad<=mu*q*p
print('hash family seeds',total,'isolation inequalities',isolation_checks)
print('coalescence graph transitions',graph_checks)
print('selector domination systems',selector_checks)
print('biased oracle cover checks',oracle_checks,'Ebad',Ebad,'bound',mu*q*p)
