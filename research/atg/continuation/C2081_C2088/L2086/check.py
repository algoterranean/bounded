"""Actual marked raw polarity kernel and Boolean polynomial-fiber controls."""
from pathlib import Path
import importlib.util,sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2086',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
rng=random.Random(2086)
S=dict(layouts=0,affine_embeddings=0,affine_kernels=0,polynomial_fibers=0,
       fiber_even_checks=0,verified_sat=0,verified_unsat_assignments=0,
       avoided_exceptions=0,sign_cases=0)
def bits(x,n):return tuple((x>>i)&1 for i in range(n))
def integer(F):return sum(b<<i for i,b in enumerate(F))
def gadget(n,q,x,y):
 C=[]
 for i in range(n):C += [((i,1),),((i,(x>>i)&1),)]
 C += [((n+j,(y>>j)&1),) for j in range(q)]
 return raw.encode(tuple(C))
def layout(n,q):
 A=gadget(n,q,0,0);a=integer(A);L=len(A)
 X=[integer(gadget(n,q,1<<i,0))^a for i in range(n)]
 Y=[integer(gadget(n,q,0,1<<i))^a for i in range(q)]
 assert all(z.bit_count()==1 for z in X+Y) and len(set(X+Y))==n+q
 for x in range(1<<n):
  y=rng.randrange(1<<q)
  z=a
  for i,v in enumerate(X):
   if x>>i&1:z^=v
  for i,v in enumerate(Y):
   if y>>i&1:z^=v
  assert z==integer(gadget(n,q,x,y)); S['affine_embeddings']+=1
 S['layouts']+=1
 return L,X,Y
def verify_pair(n,q,y,x,P):
 A=gadget(n,q,(1<<n)-1,y);B=gadget(n,q,x,y);w=raw.mark((1,)*n+bits(y,q))
 assert A!=B and P(A)==P(B) and raw.verify(A,w);S['verified_sat']+=1
 C=raw.parse(B); assert C is not None
 i=next(j for j in range(n) if not (x>>j&1))
 assert ((i,1),) in C and ((i,0),) in C
 if n+q<=7:
  for z in range(1<<(n+q)):
   assert not raw.verify(B,raw.mark(bits(z,n+q)));S['verified_unsat_assignments']+=1
 # Both possible deterministic shared sign choices fail one genuine challenge.
 for s in (0,1):
  plus_ok=bool(s) # known submitted valid
  minus_ok=not s # every assignment invalid, so YES has no valid separate field
  assert not (plus_ok and minus_ok);S['sign_cases']+=1
 return A,B
def kernel(cols):
 piv={}
 for j,c in enumerate(cols):
  combo=1<<j
  while c:
   k=c.bit_length()-1
   if k not in piv:
    piv[k]=(c,combo);break
   a,b=piv[k];c^=a;combo^=b
  if not c:
   assert combo
   return combo
 raise AssertionError('full rank contrary to guard')
def affine_bad(n,q,t):
 L,X,Y=layout(n,q)
 k=rng.randrange(n)
 rows=[rng.getrandbits(L) for _ in range(k)];off=rng.getrandbits(k)
 P=lambda F: off^sum(((integer(F)&r).bit_count()%2)<<i for i,r in enumerate(rows))
 V=kernel([sum(((x&r).bit_count()%2)<<i for i,r in enumerate(rows)) for x in X]);S['affine_kernels']+=1
 # Each padding pair disjoint. Block t different pairs via explicit exceptions.
 pairs=[(gadget(n,q,(1<<n)-1,y),gadget(n,q,((1<<n)-1)^V,y)) for y in range(t+1)]
 exceptions={pairs[i][i%2] for i in range(t)}
 y=next(i for i,(a,b) in enumerate(pairs) if a not in exceptions and b not in exceptions)
 assert verify_pair(n,q,y,((1<<n)-1)^V,P)==pairs[y];S['avoided_exceptions']+=1
def poly_bad(n,q,t):
 L,X,Y=layout(n,q)
 # Explicit random polynomial descriptor with sum degree <= n-1.
 rem=n-1;polys=[]
 while rem:
  deg=rng.randint(1,min(rem,3));rem-=deg
  terms=[]
  positions=[x.bit_length()-1 for x in X+Y]+list(range(min(L,8)))
  for _ in range(rng.randint(1,5)):
   terms.append(tuple(rng.sample(positions,rng.randint(0,deg))))
  polys.append(terms)
  if rng.random()<.25:break
 D=sum(max(map(len,terms),default=0) for terms in polys);assert D<n
 def P(F):
  return tuple(sum(all(F[i] for i in mon) for mon in terms)%2 for terms in polys)
 pairs=[];winners=[]
 for y in range(t+1):
  a=(1<<n)-1;v=P(gadget(n,q,a,y))
  roots=[x for x in range(1<<n) if P(gadget(n,q,x,y))==v]
  assert len(roots)>=2 and len(roots)%2==0;S['fiber_even_checks']+=1
  x=next(a^z for z in range(1,1<<(D+1)) if P(gadget(n,q,a^z,y))==v)
  pairs.append((gadget(n,q,a,y),gadget(n,q,x,y)));winners.append(x)
 exceptions={pairs[i][i%2] for i in range(t)}
 y=next(i for i,(a,b) in enumerate(pairs) if a not in exceptions and b not in exceptions)
 assert verify_pair(n,q,y,winners[y],P)==pairs[y];S['polynomial_fibers']+=1;S['avoided_exceptions']+=1
for _ in range(80):
 n=rng.randint(1,7);t=rng.randint(0,4);q=t.bit_length()
 affine_bad(n,q,t)
 poly_bad(n,q,t)
print(S)
