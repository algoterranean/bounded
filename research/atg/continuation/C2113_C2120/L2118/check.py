"""Monomial row replication, adaptive leakage and finite NP mask hybrid."""
from pathlib import Path
import importlib.util,sys,itertools,random
from fractions import Fraction as Q
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2118',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
rng=random.Random(2118)
stats=dict(independent_rows=0,leakage_rank_checks=0,adaptive_games=0,transcript_groups=0,
           actual_marked_packets=0,hybrid_tables=0,hybrid_coordinate_bounds=0)
def monomials(L,r):return [sum(1<<i for i in S) for k in range(r) for S in itertools.combinations(range(L),k)]
def row(x,M):return sum(1<<j for j,s in enumerate(M) if x&s==s)
def rep(v,h):return sum(((1<<h)-1)<<(j*h) for j in range(v.bit_length()) if v>>j&1)
def dot(a,z):return (a&z).bit_count()%2
def rank(xs):
 p={}
 for a in xs:
  while a:
   j=a.bit_length()-1
   if j in p:a^=p[j]
   else:p[j]=a;break
 return len(p)
for L in range(1,9):
 for r in range(1,5):
  M=monomials(L,r)
  for _ in range(20):
   xs=rng.sample(range(1<<L),min(r,1<<L));rows=[row(x,M) for x in xs]
   assert rank(rows)==len(xs);stats['independent_rows']+=1
   ell=rng.randrange(8);h=ell+1
   expanded=[rep(v,h) for v in rows];N=len(M)*h
   I=rng.sample(range(N),ell)
   side=[sum(1<<j for j in I if rng.randrange(2)) for _ in range(ell+1)]
   assert rank(expanded+side)==len(xs)+rank(side)
   stats['leakage_rank_checks']+=1
# Four actual marked raw keys with known ambient signs; their two-bit
# descriptor is injective inside each toy roster.
pool=[raw.encode((((0,1),),)),raw.encode((((0,1),),((0,0),))),raw.encode((((1,0),),)),raw.encode(((),))]
def sat_witness(F):
 C=raw.parse(F);n=raw.width(C)
 for a in itertools.product((0,1),repeat=n):
  w=raw.mark(a)
  if raw.verify(F,w):return w
 return None
for _ in range(80):
 rng.shuffle(pool);F=list(pool);W=[sat_witness(f) for f in F];truth=[int(w is not None) for w in W]
 r=3;ell=2;M=monomials(2,r);h=ell+1;N=len(M)*h
 rows=[rep(row(x,M),h) for x in range(4)]
 salt=rng.getrandbits(18);groups={};passed=0
 # Transcript records every visible prior sign and every adaptive linear
 # leakage value. Future raw is deterministic from that visible prefix.
 for z in range(1<<N):
  obs=();old={};I=set();good=True
  for t in range(r):
   x=(salt+sum((i+1)*v for i,v in enumerate(obs))+t*3)%4
   b=dot(rows[x],z)
   if x not in old:
    G=groups.setdefault((t,obs,x),[0,0]);G[b]+=1
   if b!=truth[x]:
    good=False;break
   old[x]=b;obs+=(x,b)
   if b:assert raw.verify(F[x],W[x]);stats['actual_marked_packets']+=1
   else:assert W[x] is None;stats['actual_marked_packets']+=1
   if len(I)<ell:
    i=(salt+sum(obs)*7+t)%N;I.add(i)
    leak=1<<i
    # Optional XOR with an already revealed sign row.
    if (salt+t)&1:leak^=rows[x]
    obs+=(i,dot(leak,z))
  if good:passed+=1
 assert passed*(1<<r)>=(1<<N)
 for a,b in groups.values():
  assert a==b and a>0;stats['transcript_groups']+=1
 stats['adaptive_games']+=1
# Generic finite characteristic predicates: one-coordinate hybrid
# difference from fixed-bit discriminating predicates.
for _ in range(100):
 n=3;S=range(3);sall=list(itertools.product(S,repeat=n));zall=list(itertools.product((0,1),repeat=n))
 H=[[rng.randrange(2) for s in S] for i in range(n)]
 P={(s,z):rng.randrange(2) for s in sall for z in zall}
 eta=Q(0)
 for i in range(n):
  others=[j for j in range(n) if i!=j]
  for ss in itertools.product(S,repeat=n-1):
   for zz in itertools.product((0,1),repeat=n-1):
    for b in (0,1):
     vals=[]
     for t in S:
      s=[0]*n;z=[0]*n;s[i]=t;z[i]=b
      for j,x,y in zip(others,ss,zz):s[j]=x;z[j]=y
      vals.append(P[tuple(s),tuple(z)])
     delta=Q(sum(v*H[i][t] for t,v in enumerate(vals)),len(S))-Q(sum(vals),2*len(S))
     eta=max(eta,abs(delta))
 def mass(k):
  vals=[]
  for s in sall:
   for tail in itertools.product((0,1),repeat=n-k):
    z=tuple(H[i][s[i]] for i in range(k))+tail;vals.append(P[s,z])
  return Q(sum(vals),len(vals))
 masses=[mass(k) for k in range(n+1)]
 assert abs(masses[-1]-masses[0])<=2*n*eta
 for a,b in zip(masses,masses[1:]):assert abs(a-b)<=2*eta;stats['hybrid_coordinate_bounds']+=1
 stats['hybrid_tables']+=1
print(stats)
