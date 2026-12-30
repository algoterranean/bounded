"""Explicit canonical-source replay and semantic cache with actual tiny packed Q.
Wrapper here is a fixed-sign toy specialization; generic G2156 backend separate."""
from pathlib import Path
import sys,itertools,random
from functools import lru_cache
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N=Q.N;P=Q.P
sys.path.insert(0,str(root/'C1505_C1512/A1510'))
import closure2sat as raw
rng=random.Random(2174)
stats=dict(canonical_packets=0,wrapper_packets=0,physical_steps=0,packed_bits=0,
           sources=0,canonical_fresh=0,semantic_reuses=0,distinct_raw_reuses=0,
           upgrades=0,fresh_failures=0,complete=0,exact_source_histories=0,
           validity_reflections=0)
@lru_cache(None)
def normalize(F):
 C=raw.parse(F);assert C is not None
 D=set()
 for c in C:
  s=frozenset(c)
  if any((v,1-b) in s for v,b in s):continue
  D.add(s)
 names=sorted({v for c in D for v,b in c});idx={v:i for i,v in enumerate(names)}
 K=bytes(raw.encode(tuple(sorted(tuple(sorted((idx[v],b) for v,b in c)) for c in D))))
 return K,names,raw.width(C)
@lru_cache(None)
def project(F,w):
 K,names,n=normalize(F)
 # Exact reflection: invalid original challenge -> invalid unmarked dummy.
 if not Q.val(F,w):return b''
 return bytes(raw.mark(tuple(Q.unmark(w)[j] for j in names)))
def lift(F,a):
 K,names,n=normalize(F);x=Q.unmark(a);assert x is not None and len(x)==len(names)
 w=[0]*n
 for i,j in enumerate(names):w[j]=x[i]
 return bytes(raw.mark(w))
@lru_cache(None)
def witness(F):
 C=raw.parse(F);n=raw.width(C)
 for x in itertools.product((0,1),repeat=n):
  a=bytes(raw.mark(x))
  if Q.val(F,a):return a
 return None
pool=[]
for C in [(),((),),(((0,1),),),(((0,0),),),(((0,1),(1,0)),)]:
 pool.extend([bytes(raw.encode(C)),bytes(raw.encode(C+C)),bytes(raw.encode(C+(((3,1),(3,0)),)))])
pool=list(dict.fromkeys(pool))
keys=list(dict.fromkeys(normalize(F)[0] for F in pool))
assert len(pool)>len(keys)
# Tiny literal target always fixed sign in one physical step. Tiny
# specialization of wrapper scans genuine actual raw to right wall
# before exact same sign. For these fixed-sign targets canonicalization
# need not physically be evaluated by wrapper; raw-to-key map is actual
# standard normalization, full generic G2156 wrapper verified separately.
def machines(yes):
 q=1;E=N.serialize([N.Row(q if yes else q+1,(0,0,0,0,0,1,1,1,1,1,1)) for _ in range(972)],q,5)
 # same sign terminal after scanning actual F, independent actual code.
 W=[]
 for a in range(4):
  for w in itertools.product(range(3),repeat=5):
   W.append(N.Row((q if yes else q+1) if a==3 else 0,(0,0,0,0,0,2,1,1,1,1,1)))
 return E,N.serialize(W,q,5)
def build(E,U,F,a,yes):
 ep=N.parse(E,5);q,rows=ep;f=Q.unmark(F);M=N.Machine(f,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 R=[P.snap(M)]
 while M.s<q:
  M.step();R.append(P.snap(M))
 rec=P.build(E,f,R,len(Q.unmark(U)),Q.unmark(a) if yes else None);z=bytes(Q.packet(rec))
 assert rec.yes==yes;stats['physical_steps']+=rec.t;stats['packed_bits']+=len(z)
 return z
for yes in (False,True):
 E,EE=machines(yes);U=Q.mark((1,));UU=Q.mark((1,)*3) # fixed U(e,u) before any F/elapsed
 ep=N.parse(E,5);epp=N.parse(EE,5);Z={};WR={}
 for K in keys:
  a=witness(K)
  if yes and a is None:continue
  z=build(E,U,K,a,yes);assert Q.qcheck(E,U,K,b'',z,ep);Z[K]=z;stats['canonical_packets']+=1
 @lru_cache(None)
 def targetcheck(K,c,z):return Q.qcheck(E,U,K,c,z,ep)
 @lru_cache(None)
 def wrappercheck(F,w,z):return Q.qcheck(EE,UU,F,w,z,epp)
 # Deterministic full wrapper transport for each tiny genuine
 # canonical YES/NO record and each nonidentical original raw.
 def transfer(F,w,z):
  K,_,_=normalize(F);c=project(F,w)
  assert targetcheck(K,c,z)
  kk=(F,z)
  if kk not in WR:
   a=lift(F,bytes(Q.fields(z)[4])) if yes else None
   WR[kk]=build(EE,UU,F,a,yes);stats['wrapper_packets']+=1
  z2=WR[kk];assert wrappercheck(F,w,z2)
  return z2
 for F in pool:
  K,_,n=normalize(F)
  for w in [b'']+[bytes(raw.mark(x)) for x in itertools.product((0,1),repeat=n)]:
   c=project(F,w)
   assert Q.val(F,w)==Q.val(K,c);stats['validity_reflections']+=1
   if K in Z and targetcheck(K,c,Z[K]):transfer(F,w,Z[K])
 def teacher(K,c):
  z=Z.get(K)
  return z if z is not None and targetcheck(K,c,z) else None
 @lru_cache(None)
 def zsum(z):return sum(z)
 for _ in range(160):
  salt=rng.getrandbits(24)
  def source(i,h):
   score=sum(zsum(z)*(j+1)+len(z)%31 for j,(F,w,z) in enumerate(h))
   F=pool[(salt+score+i*3)%len(pool)]
   w=witness(F) if ((salt>>i)+score)&1 else None
   return F,w if w is not None else b''
  def run(cache_on):
   h=[];cache={}
   for i in range(5):
    F,w=source(i,h);K,_,_=normalize(F);c=project(F,w)
    if cache_on and K in cache:
     oldF,z=cache[K]
     if not yes and Q.val(K,c):
      assert Q.val(F,w);stats['upgrades']+=1;return h,(i,F,w)
     assert targetcheck(K,c,z)
     stats['semantic_reuses']+=1;stats['distinct_raw_reuses']+=F!=oldF
    else:
     z=teacher(K,c)
     if cache_on:stats['canonical_fresh']+=1
     if z is None:
      if cache_on:stats['fresh_failures']+=1
      return h,(i,F,w)
     if cache_on:cache[K]=(F,z)
    zz=transfer(F,w,z)
    h.append((F,w,zz))
   if cache_on:stats['complete']+=1
   return h,None
  assert run(False)==run(True)
  stats['sources']+=1;stats['exact_source_histories']+=1
print(stats)
