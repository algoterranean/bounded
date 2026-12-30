from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
from missed_family import Family
N=Q.N;rng=Random(3145)
# h=3, actual all legal raw CNFs within 33 bits, malformed random samples.
F=Family(N,3);q=F.q;mx=0;checks=bad=0
print('actual finite game states',q,'dense bits',len(F.E),'legal raws',len(F.legal),'SAT raws',len(F.sat),'switch bits',len(F.pos),flush=True)
for x in product(range(2),repeat=F.h):
 F.choose(x);miss=F.missed(x);assert miss in F.sat
 failures=[]
 for raw,w in F.legal.items():
  sign,t,_=F.run(raw);mx=max(mx,t);checks+=1
  assert sign==(w is not None and raw!=miss),(x,raw,sign,w)
  if w is not None and not sign:failures.append(raw)
 assert failures==[miss]
 for _ in range(128):
  raw=tuple(rng.randrange(2) for _ in range(rng.randrange(F.L+1)))
  if raw not in F.legal:
   assert not F.run(raw)[0];bad+=1
 # Actual Q on unique missed input, actual different correct SAT and UNSAT.
 for raw in (miss,next(r for r in F.sat if r!=miss),next(r for r,w in F.legal.items() if w is None)):
  sign,t,H=F.run(raw,Q);w=F.legal[raw] or ()
  z=Q.build(F.E,raw,H,10,F.legal[raw] if sign else None)
  ok=Q.check_q(F.E,Q.mark(raw),Q.mark([1]*10),Q.mark(w),z,(q,F.rows))
  assert ok==(raw!=miss)
print('actual exhaustive legal raw runs',checks,'malformed sample rejects',bad,'unique failed raws',2**F.h,'native Q',3*2**F.h,'max elapsed',mx,flush=True)
# One-round actual source outputs injectively read low destination bits, plus
# valid satisfying challenge determined by first sign. Rank of padded literal
# output after subtract baseline exactly h, all equality fibers singleton.
keys=[F.missed(x)for x in product(range(2),repeat=F.h)]
assert len(set(keys))==2**F.h
for x in product(range(2),repeat=F.h):
 F.choose(x);read=tuple(F.E[i]for i in F.pos);assert read==x
 raw=F.missed(read);w=(1-read[0],);assert N.raw_verify(raw,w)
print('actual one-round source decode switch→raw→Val',len(keys),'zero equality fiber',sum(k==keys[0]for k in keys),'literal differing positions',F.var)
# Finite covering obstruction for r transcript keys: exact literal missed raw
# injectivity implies at most r inputs, independently of arbitrary history.
n=0
for r in range(1,5):
 for ks in product(keys,repeat=r):
  covered=[x for x in product(range(2),repeat=F.h)if F.missed(x) in ks]
  assert len(covered)<=r;n+=1
print('finite selected-source cover controls',n)
