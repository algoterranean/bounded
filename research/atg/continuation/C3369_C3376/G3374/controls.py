"""Physical raw padding / sparse advice routing controls, not a SAT-advice oracle."""
import itertools,sys,importlib.util,random
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2001_C2008/G2004/packed_q.py'
s=importlib.util.spec_from_file_location('packed_q3374',p);Q=importlib.util.module_from_spec(s);sys.modules[s.name]=Q;s.loader.exec_module(Q)
N=Q.N
taut=N.encode_formula([[(0,True),(0,False)]])
assert len(taut)==24
def table(a,k):
 return sorted(set(a**j+r for j in range(1,k+1) for r in range(24)))
def select(n,a,k):
 return min(z for z in table(a,k) if z>=n and z%24==n%24)
rng=random.Random(3374)
raws=[(),N.encode_formula([[]]),N.encode_formula([[(0,True)]]),N.encode_formula([[(0,True)],[(0,False)]])]
ls=[(i,bool(b)) for i in range(2) for b in range(2)]
for _ in range(30):
 raws.append(N.encode_formula([[rng.choice(ls) for _ in range(rng.randrange(4))] for _ in range(rng.randrange(1,4))]))
assigns=[z for m in range(3) for z in itertools.product(range(2),repeat=m)]
controls=vals=aliases=physical=0
for a,k in [(3,5),(4,4),(8,3),(25,2),(40,2)]:
 for F in raws:
  n=len(F)
  if n>a**k:continue
  L=select(n,a,k)
  assert L>=n and (L-n)%24==0 and L<=a*(n+1)+23 and L<=a**k+23
  if a>=25:assert a<=L<=a**(k+1)
  G=F+taut*((L-n)//24)
  assert len(G)==L
  orig=[w for w in assigns if N.raw_verify(F,w)]
  padded=[w for w in assigns if N.raw_verify(G,w)]
  assert bool(orig)==bool(padded)
  vals+=2*len(assigns)
  for w in orig:
   lift=w if w or L==n else (0,)
   assert N.raw_verify(G,lift);aliases+=1
  for w in padded:
   proj=w if F else ()
   assert N.raw_verify(F,proj);aliases+=1
  controls+=1;physical+=len(G)
grid=0
for _ in range(1000):
 a=rng.randrange(2,50);k=rng.randrange(1,6)
 n=rng.randrange(a**k+1)
 L=select(n,a,k)
 assert n<=L<=a*(n+1)+23 and L<=a**k+23 and (L-n)%24==0
 grid+=1
# Literal native hardwired data write prefix; independent of the unimplemented
# generic A evaluator. Table sizes and actual first terminal records are real.
load=bits=qcheck=0
F=raws[2];w=(1,)
for data in [(0,), (1,0), (1,1,0,1), (0,1,1,0,0,1)]:
 q=len(data)+1
 rows=[]
 for i in range(q):
  if i<len(data):row=N.Row(i+1,(0,0,1+data[i],0,0)+(1,1,1,2,1,1))
  else:row=N.Row(q,(0,)*5+(1,)*6)
  rows.extend([row]*N.SCAN_D)
 E=N.serialize(rows,q,5)
 pa=N.parse(E,5);assert pa is not None
 M=N.Machine(F,5,q,lambda s,a,w:pa[1][N.scan_index(s,a,w)])
 hist=[Q.snap(M)]
 while M.s<q:M.step();hist.append(Q.snap(M))
 assert tuple(M.tapes[2].get(i,0)-1 for i in range(len(data)))==data
 cert=Q.build(E,F,hist,2,w)
 assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(w),cert,pa)
 load+=1;bits+=len(E);qcheck+=1
print('literal padding routes',controls,'raw Val',vals,'lift/project',aliases,'padded bits',physical,'arithmetic routes',grid)
print('actual native hardwired tiny data loaders',load,'serialized bits',bits,'genuine Q',qcheck)
