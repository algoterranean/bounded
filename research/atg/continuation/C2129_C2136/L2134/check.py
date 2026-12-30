"""Fingerprint-only reserves + coefficient rank correction, finite diagnostics."""
from pathlib import Path
import importlib.util,sys,itertools,random,math
from fractions import Fraction as Q
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2134',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
rng=random.Random(2134)
stats=dict(fields=0,raw_lists=0,field_points=0,collision_free=0,rank_corrections=0,
           fingerprint_reserve_products=0,massive_touches=0,unchanged_coeffs=0,
           hybrid_tables=0,hybrid_matches=0,raw_truth_checks=0)
def mod(a,b):
 while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
 return a
def mul(a,b,p):
 z=0
 while b:
  if b&1:z^=a
  b>>=1;a<<=1
 return mod(z,p)
def gcd(a,b):
 while b:a,b=b,mod(a,b)
 return a
def irreducible(p,t):
 x=mod(2,p);z=x
 for i in range(1,t+1):
  z=mul(z,z,p)
  if i<=t//2 and gcd(p,z^x)!=1:return False
 return z==x
def field(t):
 p=next(p for p in range((1<<t)+1,1<<(t+1),2) if irreducible(p,t))
 stats['fields']+=1;return p
def fp(x,a,p):
 z=1
 for b in reversed(x):z=mul(z,a,p)^b
 return z
def monomials(t,r):return [sum(1<<i for i in S) for k in range(r) for S in itertools.combinations(range(t),k)]
def row(x,M):return sum(1<<j for j,s in enumerate(M) if x&s==s)
def rep(v,h):return sum(((1<<h)-1)<<(j*h) for j in range(v.bit_length()) if v>>j&1)
def rank(xs):
 piv={}
 for a in xs:
  while a:
   j=a.bit_length()-1
   if j in piv:a^=piv[j]
   else:piv[j]=a;break
 return len(piv)
def sat(F):
 C=raw.parse(F);n=raw.width(C)
 for w in itertools.product((0,1),repeat=n):
  if raw.verify(F,raw.mark(w)):return 1
 return 0
pool=[raw.encode(()),raw.encode(((),))]
for j in range(3):
 for b in (0,1):
  pool.extend([raw.encode((((j,b),),)),raw.encode((((j,b),),((j,1-b),)))])
pool=list(dict.fromkeys(pool))
r=3;B=max(map(len,pool));t=(2*r*r*(B+1)-1).bit_length();p=field(t);M=monomials(t,r)
assert (1<<t)>=2*r*r*(B+1)
for _ in range(40):
 xs=rng.sample(pool,r);truth=[sat(x) for x in xs];stats['raw_truth_checks']+=r
 good=[]
 for a in range(1<<t):
  ys=[fp(x,a,p) for x in xs];stats['field_points']+=1
  if len(set(ys))==r:good.append((a,ys));stats['collision_free']+=1
 assert 2*len(good)>=(1<<t)
 stats['raw_lists']+=1
 h=rng.randrange(2,5)
 # Fingerprint groups leave arbitrary nonzero subsets. Coefficient
 # groups leave precisely one untouched copy, so total touches huge.
 unread=[rng.randrange(1,h+1) for _ in range(t)]
 count=math.prod(unread);den=h**t
 assert count>=1 and Q(count,den)==math.prod(Q(u,h) for u in unread)
 # Explicit finite enumeration for short prefix of groups verifies exact
 # product, independent of addresses of touched copies.
 k=min(4,t);total=sum(all(x<u for x,u in zip(v,unread)) for v in itertools.product(range(h),repeat=k))
 assert total==math.prod(unread[:k]);stats['fingerprint_reserve_products']+=1
 reserve=[j*h+rng.randrange(h) for j in range(len(M))]
 N=len(M)*h;touched=set(range(N))-set(reserve)
 assert len(touched)>h-1;stats['massive_touches']+=1
 for a,ys in rng.sample(good,6):
  R=[rep(row(y,M),h) for y in ys]
  cols=lambda I:[sum(((w>>i)&1)<<j for j,w in enumerate(R)) for i in I]
  assert rank(cols(reserve))==r
  piv=[]
  for i in reserve:
   if rank(cols(piv+[i]))>len(piv):piv.append(i)
  z=rng.getrandbits(N);base=z&~sum(1<<i for i in piv);target=sum(b<<j for j,b in enumerate(truth))
  candidates=[base|sum(((v>>j)&1)<<i for j,i in enumerate(piv)) for v in range(1<<r)]
  zh=[v for v in candidates if sum(((v&w).bit_count()%2)<<j for j,w in enumerate(R))==target]
  assert len(zh)==1 and all((z>>i&1)==(zh[0]>>i&1) for i in touched)
  stats['rank_corrections']+=1;stats['unchanged_coeffs']+=len(touched)
# Exact finite hybrid analog: 2 fingerprint blocks and 2 coefficient
# pivot blocks, binary public seed values, arbitrary predicate B(s,zf).
S=list(itertools.product((0,1),repeat=4));Z=list(itertools.product((0,1),repeat=2))
for _ in range(100):
 H=[[rng.randrange(2) for _ in range(2)] for i in range(4)]
 B={(s,z):rng.randrange(2) for s in S for z in Z}
 # Coefficient pivot target b is fixed; their actual bits stay visible
 # as restricted predicate constants when varying a fingerprint seed.
 e=Q(0);b=tuple(rng.randrange(2) for _ in range(2))
 def matches(s):return tuple(H[i+2][s[i+2]] for i in range(2))==b
 for i in range(4):
  other=[j for j in range(4) if j!=i]
  for ss in itertools.product((0,1),repeat=3):
   for z in Z:
    for v in (0,1):
     vals=[]
     for si in (0,1):
      s=[0]*4;s[i]=si
      for j,x in zip(other,ss):s[j]=x
      s=tuple(s);zz=list(z)
      if i<2:zz[i]=v
      value=B[s,tuple(zz)]
      if i<2:value*=matches(s)
      vals.append(value)
     e=max(e,abs(Q(sum(H[i][si]*vals[si] for si in (0,1)),2)-Q(sum(vals),4)))
 def match_mass(k):
  vals=[]
  for s in S:
   for tail in itertools.product((0,1),repeat=2-k):
    z=tuple(H[i][s[i]] for i in range(k))+tail;vals.append(B[s,z]*matches(s))
  return Q(sum(vals),len(vals))
 assert abs(match_mass(2)-match_mass(0))<=4*e
 p0=Q(sum(B.values()),len(B));p2=match_mass(0)
 # As a coarse diagnostic this matching bound follows from the same
 # conditional discrepancy, including fixed earlier matches.
 assert p2>=p0/4-2*e;stats['hybrid_tables']+=1;stats['hybrid_matches']+=1
print(stats)
