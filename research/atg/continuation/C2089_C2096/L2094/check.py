"""Actual historical marked raw local feasibility; ideal signs, synthetic record IDs.
Rate arithmetic and finite NP-event mass diagnostics, not hardness/native compiler.
"""
from pathlib import Path
import importlib.util,sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2094',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
rng=random.Random(2094)
stats=dict(rate_checks=0,mask_tables=0,first_queries=0,eligible=0,second_truth=0,
           final_masks=0,actual_passing_dialogues=0,raw_width_checks=0)
# Dyadic numerator coefficients: physically charged K3, and lower
# predictor exponents K1,K2. c = 1/16, ε = 1/2.
D=2**30; K1=12; K2=20; K3=32
p1=1;p2=2**10;p3=2**21
assert 64*K1*p1 < p2 and 64*K2*p2 < p3 and 8*K3*p3 < D
for e in range(35,80):
 d=1<<e;b=d.bit_length()-1;S=d*b
 L=p1*S//D;m2=p2*S//D;m3=p3*S//D
 assert 64*K1*L<m2 and 64*K2*m2<m3 and 8*K3*m3<S
 # Short raw search and large raw input-dependent exponent have ample gap.
 assert int(d**0.5)<d//2
 stats['rate_checks']+=1
for a in range(13):
 for b in range(a+1):
  for a1 in range(a+1):
   for b1 in range(min(b,a1)+1):
    if a1-b1>a-b:continue
    ep=max(abs(2*a1-a),abs(2*b1-b))
    assert a-3*ep<=2*(a-a1-b+2*b1)
    stats['mask_tables']+=1
mark=raw.mark
pool=[raw.encode(()),raw.encode(((),)),(1,0,0)]
for i in range(5):
 for v in (0,1):
  pool.extend([raw.encode((((i,v),),)),raw.encode((((i,v),),((i,1-v),)))])
def assignments(F):
 C=raw.parse(F)
 if C is None:return []
 n=raw.width(C);assert n<=len(F);stats['raw_width_checks']+=1
 return [mark(a) for a in itertools.product((0,1),repeat=n) if raw.verify(F,mark(a))]
W={F:assignments(F) for F in pool}
short=15;bound=2
def guard(F): return raw.parse(F) is None
def small(F):return len(F)<=short
def eligible(F): return guard(F) or small(F) or raw.width(raw.parse(F))<=bound
def true_sign(F):return bool(W[F])
def possible(F,submitted,sgn):
 if guard(F):return [None]
 if sgn:return W[F]
 return [] if raw.verify(F,submitted) else [None]
def code_sign(F,F1,F2,E,h2,h3):
 if guard(F) or small(F) or (F==F1 and E):return true_sign(F)
 if E and F==F2:return h2
 return h3
# Candidate W supplied raw needs not be generated from low-dimensional chart;
# toy challenge maps may inspect arbitrary previous witnesses.
for _ in range(600):
 F1=rng.choice(pool); stats['first_queries']+=1
 E=eligible(F1)
 if not E:continue
 stats['eligible']+=1
 w1=mark(tuple(rng.randrange(2) for _ in range(5)))
 v1=(W[F1] or [None])[0]
 assert v1 in possible(F1,w1,true_sign(F1))
 F2=rng.choice(pool);w2=mark(tuple(rng.randrange(2) for _ in range(5)))
 context={}
 for v2 in [None]+W[F2]:
  context[v2]=(rng.choice(pool),mark(tuple(rng.randrange(2) for _ in range(5))))
 for h2 in (False,True):
  s2=code_sign(F2,F1,F2,E,h2,False)
  if s2==true_sign(F2):stats['second_truth']+=1
  vs=possible(F2,w2,s2)
  masks=[]
  for b in (False,True):
   P=False
   for v2 in vs:
    F3,w3=context[v2]
    s3=code_sign(F3,F1,F2,E,h2,b)
    if possible(F3,w3,s3):
     P=True;stats['actual_passing_dialogues']+=1
   masks.append(P);stats['final_masks']+=1
  if s2==true_sign(F2):assert any(masks)
print(stats)
