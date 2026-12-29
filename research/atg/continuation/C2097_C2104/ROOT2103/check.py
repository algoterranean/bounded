"""Finite adaptive source model with actual historical marked raw Val.
History/core IDs synthetic; no hardness or native compiler test."""
import importlib.util,sys,random,itertools,hashlib
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2103',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
rng=random.Random(2103)
pool=list(dict.fromkeys([raw.encode(()),raw.encode(((),)),(1,0,0)]+
   [raw.encode(F) for i in range(4) for b in (0,1) for F in ((((i,b),),),(((i,b),),((i,1-b),))) ]))
def allw(F):
 C=raw.parse(F)
 if C is None:return []
 return [raw.mark(x) for x in itertools.product((0,1),repeat=raw.width(C)) if raw.verify(F,raw.mark(x))]
W={F:allw(F) for F in pool}
def sat(F):return bool(W[F])
def guard(F):return raw.parse(F) is None
all_sub=[None]+list(dict.fromkeys(v for ws in W.values() for v in ws))
counts=dict(contexts=0,known_complete=0,truth_first=0,arrival_prefixes=0,match_second=0,
   complete_after=0,opposite_yes=0,opposite_no=0,known_prefix_packets=0,all_actual_checks=0,
   distinct_residual=0,mask_tables=0)
def verify(F,w):return w is not None and raw.verify(F,w)
def packet(q,sgn,w=None):
 F,sub=q
 if guard(F):assert w is None
 elif sgn:assert verify(F,w)
 else:assert not verify(F,sub) and w is None
 counts['all_actual_checks']+=1
 # Synthetic history identifier deterministic in actual literal code, raw and sign:
 # real proof uses full physical histories; never use toy ID as genuine Q.
 return (F,sub,sgn,w)
def choices(q,sgn,canonical=False):
 F,sub=q
 if guard(F):return [None]
 if sgn:return W[F][:1] if canonical else W[F]
 return [None] if not verify(F,sub) else []
for case in range(1500):
 r=rng.randint(1,9)
 known=set(F for F in pool if guard(F) or rng.randrange(3)==0)
 sgns=[bool(rng.randrange(2)),bool(rng.randrange(2))]
 def ask(path):
  h=hashlib.sha256(repr((case,sgns,path)).encode()).digest()
  i=int.from_bytes(h[:4],'big')%len(pool)
  j=int.from_bytes(h[4:8],'big')%len(all_sub)
  return pool[i],all_sub[j]
 counts['contexts']+=1
 path=()
 while len(path)<r:
  q=ask(path);F,sub=q
  if F not in known:break
  path+=(packet(q,sat(F),choices(q,sat(F),True)[0]),);counts['known_prefix_packets']+=1
 if len(path)==r:counts['known_complete']+=1;continue
 A=F;h2,h3=sgns
 if h2!=sat(A):continue
 counts['truth_first']+=1
 # Enumerate NP prefix existential paths to first fresh residual; no h3 packet.
 arrivals=[];completed=[]
 def explore(path):
  if len(path)==r:completed.append(path);return
  q=ask(path);F,_=q
  if F not in known and F!=A:
   arrivals.append((path,q));return
  bit=sat(F) if F in known else h2
  for w in choices(q,bit,canonical=F in known):explore(path+(packet(q,bit,w),))
 explore(path);counts['arrival_prefixes']+=len(arrivals)
 assert arrivals or completed
 if completed:counts['complete_after']+=1;continue
 P=any(sat(q[0]) for path,q in arrivals)
 if P!=h3:continue
 path,q=next((path,q) for path,q in arrivals if sat(q[0])==h3)
 B=q[0];assert B not in known and B!=A
 assert choices(q,h3)
 path+=(packet(q,h3,choices(q,h3,True)[0]),);counts['match_second']+=1
 failed=False
 while len(path)<r:
  q=ask(path);F,sub=q
  bit=sat(F) if F in known else (h2 if F==A else h3)
  opts=choices(q,bit,True)
  if not opts:
   assert F not in known and F not in (A,B) and sat(F)!=h3
   if h3:counts['opposite_yes']+=1;assert not sat(F)
   else:counts['opposite_no']+=1;assert verify(F,sub)
   counts['distinct_residual']+=1;failed=True;break
  path+=(packet(q,bit,opts[0]),)
 if not failed:counts['complete_after']+=1;assert len(path)==r
# Exact correlation identity, allowing arbitrary overlap T∩P.
for t in range(17):
 for p in range(t+1):
  for t1 in range(t+1):
   for p1 in range(min(p,t1)+1):
    if t1-p1>t-p:continue
    err=max(abs(2*t1-t),abs(2*p1-p))
    good=p1+(t-p-(t1-p1))
    assert 2*good==t+2*(2*p1-p)-(2*t1-t)
    assert t<=2*good+3*err
    counts['mask_tables']+=1
print(counts)
