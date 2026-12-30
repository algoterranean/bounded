"""Ordinary finite mask arithmetic and real marked raw polarity controls.
No circuit hardness or physical native history compiler claimed."""
from pathlib import Path
import importlib.util,sys,random,itertools,hashlib
from fractions import Fraction as Q
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2111',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
rng=random.Random(2111)
def satw(F):
 C=raw.parse(F)
 assert C is not None
 return [raw.mark(x) for x in itertools.product((0,1),repeat=raw.width(C)) if raw.verify(F,raw.mark(x))]
def norm(F):
 C=raw.parse(F);assert C is not None
 N=[]
 for c in C:
  s=set(c)
  if any((v,1-b) in s for v,b in s):continue
  N.append(tuple(sorted(s)))
 V={v for c in N for v,b in c}
 names={v:i for i,v in enumerate(sorted(V))}
 return raw.encode(tuple(sorted(set(tuple((names[v],b) for v,b in c) for c in N))))
def pad(C):
 out=list(C)
 if C:out+=rng.choices(C,k=rng.randrange(0,4))
 i=rng.randrange(0,6);out+=[((i,0),(i,1))];rng.shuffle(out)
 return raw.encode(tuple(out))
raw_checks=0
for _ in range(200):
 C=tuple(tuple((rng.randrange(4),rng.randrange(2)) for _ in range(rng.randrange(5))) for __ in range(rng.randrange(5)))
 F=raw.encode(C);K=pad(C)
 N=norm(F);assert norm(K)==N and bool(satw(F))==bool(satw(K))==bool(satw(N))
 raw_checks+=1
# Seed-dependent deterministic palette truth tables. For each fixed other-seed group,
# measure max discrepancy of just the NP intersections in the proof.
table_cases=conditional_groups=0
for _ in range(180):
 k=rng.randrange(1,5)
 S=list(itertools.product(range(4),repeat=k));size=len(S)
 # Independently sampled per-seed cheap-representative truth pattern and E.
 B={s:tuple(bool(rng.randrange(2)) for i in range(k)) for s in S}
 E={s:bool(rng.randrange(4)) for s in S}
 def h(s,i):return bool(s[i]&1)
 err=Q(0);p0=Q(sum(E.values()),size);ps=[p0]
 for i in range(k):
  groups={}
  for s in S:groups.setdefault(s[:i]+s[i+1:],[]).append(s)
  for G in groups.values():
   hprev=tuple(h(G[0],j) for j in range(i))
   def U(s):return E[s] and all(B[s][j] for j in range(i) if hprev[j])
   def V(s):return any(B[s][j] for j in range(i) if not hprev[j])
   def M(s):return U(s) and not V(s)
   def P1(s):return U(s) and B[s][i]
   def P0(s):return U(s)
   def Q0(s):return V(s) or B[s][i]
   def disc(f):return Q(sum(f(s) and h(s,i) for s in G),len(G))-Q(sum(f(s) for s in G),2*len(G))
   e=max(abs(disc(f)) for f in [P1,lambda s:P1(s) and V(s),P0,lambda s:P0(s) and Q0(s)])
   assert abs(disc(lambda s:M(s) and B[s][i]))<=2*e
   assert abs(disc(lambda s:M(s) and not B[s][i]))<=2*e
   prev=Q(sum(M(s) for s in G),len(G))
   nxt=Q(sum(M(s) and h(s,i)==B[s][i] for s in G),len(G))
   assert nxt>=prev/2-4*e
   err=max(err,e);conditional_groups+=1
  ps.append(Q(sum(E[s] and all(h(s,j)==B[s][j] for j in range(i+1)) for s in S),size))
  assert ps[-1]>=ps[-2]/2-4*err
 assert ps[-1]>=p0/2**k-8*err
 table_cases+=1
# Actual raw chronology: query order chosen adaptively from prior witness/records.
# Palette already truthful: every in-palette query must pass, or escape.
pool=[]
for i in range(4):
 for b in (0,1):
  for C in [(((i,b),),),(((i,b),),((i,1-b),))]:
   pool.append(pad(C))
pool=list(dict.fromkeys(pool))
keys=list(dict.fromkeys(map(norm,pool)))
complete=escape=packets=0
for c in range(800):
 chosen=set(rng.sample(keys,rng.randrange(1,len(keys)+1)))
 path=()
 for i in range(rng.randrange(1,10)):
  q=int.from_bytes(hashlib.sha256(repr((c,path)).encode()).digest()[:4],'big')%len(pool)
  F=pool[q];N=norm(F)
  if N not in chosen:escape+=1;break
  bit=bool(satw(N));actual=satw(F);assert bit==bool(actual)
  sub=raw.mark(tuple(rng.randrange(2) for _ in range(raw.width(raw.parse(F)))))
  if bit:w=rng.choice(actual);assert raw.verify(F,w)
  else:w=None;assert not raw.verify(F,sub)
  path+=(F,sub,bit,w);packets+=1
 else:complete+=1
assert complete+escape==800
print('real marked normalization controls',raw_checks,'seed-dependent mask tables',table_cases,'conditional groups',conditional_groups)
print('adaptive palette games',800,'complete',complete,'escape',escape,'actual Val packets',packets)
# Finite union bound over small partial sign patterns, with arbitrary overlapping masks.
union_tests=0
for _ in range(100):
 k=rng.randrange(1,8);r=rng.randrange(1,min(k,4)+1)
 S=list(itertools.product(range(2),repeat=k));size=len(S)
 # Synthetic total counterfactual cover: every seed belongs to at least its selected truthful pattern.
 patterns={}
 for s in S:
  ids=tuple(sorted(rng.sample(range(k),rng.randrange(0,r+1))))
  signs=tuple(rng.randrange(2) for _ in ids)
  patterns.setdefault((ids,signs),set()).add(s)
 eta=Q(0)
 for (ids,b),M in patterns.items():
  old=set(M)
  for i,bit in zip(ids,b):
   new={s for s in old if s[i]==bit}
   eta=max(eta, Q(len(old),2*size)-Q(len(new),size))
   old=new
  assert Q(len(old),size)>=Q(len(M),size)/2**len(ids)-2*eta
  union_tests+=1
 # If every full match were absent, the resulting pattern/union bounds follow.
 if all(not any(all(s[i]==b for i,b in zip(ids,bs)) for s in M)
           for (ids,bs),M in patterns.items()):
  assert 1<=4*2**r*(2*k+2)**r*max(eta,0)
# Fixed polynomial hard exponent can pay any fixed polynomial forecast/count overhead.
for q in range(1,40):
 for r in range(1,9):
  kappa=256*(q*r+q+10) # illustrative c=1/16 and d=m²
  assert kappa//16 > 2*q*r+2*q+5
print('partial-index mask controls',union_tests,'sparse single-rate exponent checks',39*8)
