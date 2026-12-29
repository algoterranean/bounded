from itertools import product
import random
def par(x):return x.bit_count()&1
def xs(V):
 r=0
 for v in V:r^=v
 return r
def proj(a,S):return sum(((a>>i)&1)<<j for j,i in enumerate(S))
def image(rows,q):return {sum(par(v&r)<<i for i,v in enumerate(rows)) for r in range(1<<q)}
def classify(rows,a,q,S):
 R=[rows[i] for i in S];A=proj(a,S);I=image(R,q)
 unauthorized=A in I
 if unauthorized:
  assert {x^A for x in I}==I
  return False,None
 dual=next(l for l in range(1<<len(S)) if par(l&A) and xs(v for j,v in enumerate(R) if l>>j&1)==0)
 for r in range(1<<q):
  for w in (0,1):
   sh=sum((par(v&r)^(((A>>i)&1)&w))<<i for i,v in enumerate(R))
   assert par(dual&sh)==w
 assert len(I|{x^A for x in I})==2*len(I)
 return True,dual
counts=[0,0]
for rows in product(range(4),repeat=3):
 for a in range(8):
  for m in range(8):
   S=[i for i in range(3) if m>>i&1];z,_=classify(rows,a,2,S);counts[z]+=1
print('exhaustive t3 q2 access controls unauthorized/authorized',counts)
for t in range(2,9):
 q=t-1;rows=[1<<i for i in range(q)]+[(1<<q)-1];a=1<<(t-1)
 for m in range(1<<t):
  S=[i for i in range(t) if m>>i&1];z,_=classify(rows,a,q,S);assert z==(m==(1<<t)-1)
print('t-of-t all subset controls',sum(1<<t for t in range(2,9)))
rows=[1,1,2,2];a=0b1010
for m in range(16):
 S=[i for i in range(4) if m>>i&1];z,_=classify(rows,a,2,S);assert z==((m&3)==3 or (m&12)==12)
print('two authorized pairs access family 16 checks')
r=random.Random(2197);u=z=0
for _ in range(100):
 t=4;q=2;rows=[r.randrange(4) for _ in range(t)];a=r.randrange(16);S=[i for i in range(t) if r.randrange(2)]
 auth,dual=classify(rows,a,q,S);R=[rows[i] for i in S];A=proj(a,S)
 def dist(w):
  out={}
  for pads in product(range(8),repeat=q):
   sh=tuple(xs(pads[j] for j in range(q) if v>>j&1) ^ (w if A>>i&1 else 0) for i,v in enumerate(R))
   out[sh]=out.get(sh,0)+1
  return out
 if not auth:assert dist(0)==dist(7);u+=1
 else:
  assert set(dist(0)).isdisjoint(dist(7));z+=1
  assert all(xs(s for j,s in enumerate(sh) if dual>>j&1)==7 for sh in dist(7))
print('3-bit exact distribution controls',u,z)
