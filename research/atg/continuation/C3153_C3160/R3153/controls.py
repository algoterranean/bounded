from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
from poly_family import Family,legal_cnfs,witness
N=Q.N;rng=Random(3153)
total=bad=qc=mx=0
for h in (1,2,3):
 F=Family(N,h);q=F.q
 legal={tuple(N.encode_formula(C)):witness(N,tuple(N.encode_formula(C)),C)for C in legal_cnfs(F.L//3)}
 sat={raw:w for raw,w in legal.items()if w is not None}
 print('actual polynomial native family h',h,'M',F.M,'parser states',F.parser_states,'total states',q,'dense bits',len(F.E),'legal raw',len(legal),'degree',F.degree(),flush=True)
 for x in product((0,1),repeat=h):
  F.choose(x);miss=F.missed(x);failures=[]
  assert tuple(F.E[p]for p in F.pos)==x
  for raw,w in legal.items():
   sign,t,_=F.run(raw);mx=max(mx,t);total+=1
   assert sign==(w is not None and raw!=miss),(h,x,raw,w,sign)
   if w is not None and not sign:failures.append(raw)
  assert failures==[miss]
  for _ in range(24):
   raw=tuple(rng.randrange(2)for _ in range(rng.randrange(F.L+1)))
   if raw not in legal:assert not F.run(raw)[0];bad+=1
  # Actual positive and unique faulty Q at every h; small h1 actual UNSAT
  # fallback complete physical record manageable, larger iteration traces not packed.
  cases=[miss,next(raw for raw,w in sat.items()if raw!=miss and raw)]
  if h==1:cases.append(next(raw for raw,w in legal.items()if w is None))
  for raw in cases:
   sign,t,H=F.run(raw,Q);w=legal[raw]or()
   z=Q.build(F.E,raw,H,F.degree(),legal[raw]if sign else None)
   ok=Q.check_q(F.E,Q.mark(raw),Q.mark([1]*F.degree()),Q.mark(w),z,(q,F.rows))
   assert ok==(raw!=miss);qc+=1
print('actual legal raw runs',total,'malformed rejects',bad,'Q packets',qc,'max elapsed',mx,flush=True)
# Structural quantitative state growth (actual finite state graph counts and
# comparator count, without allocating huge tables or enumerating assignments).
from poly_family import states
for h in (1,2,4,8,32,64,128):
 L=6+9*h;M=max(1,(L-12)//3);ss,_=states(M)
 assert len(ss)<=M+250
 qmax=1+(L+1)+len(ss)+3*h
 assert qmax<=15*h+260
 print('structural actual graph states',h,len(ss),'table states bound',qmax)
