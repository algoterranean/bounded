from pathlib import Path
import importlib.util, sys, itertools, random
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
F=[raw.encode(C) for C in ([((0,1),)], [((0,0),)], [((0,1),),((0,0),)], [((0,1),(1,1))], [()], [((0,0),(1,1))])]
V=[next((raw.mark(w) for w in itertools.product((0,1),repeat=raw.width(raw.parse(f))) if raw.verify(f,raw.mark(w))),None) for f in F]
assert all(V[j] for j in [0,1,3,5]) and V[2] is None and V[4] is None
DUMMY=('dummy',)
# Diagnostic explicit recursively replayed records, not historical physical rows.
def valid(q):return q[0]=='search' and raw.verify(F[q[1]],q[2])
def build_source(seed):
 rng=random.Random(seed);table=[tuple(rng.randrange(37) for _ in range(8)) for _ in range(4)]
 def W(i,prior):
  a,b,c,d,e,f,g,h=table[i]
  # Whole earlier diagnostic history affects actual new raw and submitted witness.
  digest=sum(sum(ord(x) for x in repr(z)) for z in prior)
  k=(a+b*digest+g*i)%len(F)
  if (c+digest)%5==0:return ('safety',k)
  w=V[k] if V[k] is not None and (d+e*digest+f)%3 else ()
  return ('search',k,w)
 return W
def replay(W,force=None):
 seen={}
 def run(k,limit):
  prior=[]
  for i in range(4):
   q=W(i,prior)
   if not valid(q): prior.append(DUMMY);continue
   j=q[1]
   if j==k:return ('yes',k,q[2],i,tuple(prior))
   assert i<limit, (i,limit,k,j)
   z=run(j,i+1)
   assert z[0]=='yes' and raw.verify(F[j],z[2])
   prior.append(z)
  return ('no',k,tuple(prior))
 prior=[];first={};upgrade=0
 for i in range(4):
  q=W(i,prior)
  if valid(q):
   j=q[1]
   z=run(j,i+1)
   assert z[0]=='yes' and raw.verify(F[j],z[2])
   if j in first: assert z==first[j]
   else:first[j]=z
   if j in seen and not seen[j]:upgrade+=1
  else:z=DUMMY
  if q[0]=='search':seen[q[1]]=seen.get(q[1],False) or valid(q)
  prior.append(z)
 # Diagnostic actual input-only behavior with any formula, even off-roster.
 for j in range(len(F)):
  z=run(j,5)
  assert z[0]=='no' or raw.verify(F[j],z[2])
  if j in first:assert z==first[j]
 return upgrade
cnt=sum(replay(build_source(seed)) for seed in range(1024))
assert cnt>0
def repeated(i,z):
 return ('search',0,() if i==0 else V[0])
assert replay(repeated)>=1
print('actual raw guarded-source diagnostic dialogues',1024,'first invalid later valid upgrades handled',cnt,'fixed repeated-upgrade case passed')
# Exact binary resource rate and uniform raw-polynomial factor arithmetic.
for d in range(32,2000):
 R=(d+2)**((d+4).bit_length().bit_length())
 assert R.bit_length()<d if d>=64 else True
 for k in range(2,12):
  if d>=512 and (d+4).bit_length().bit_length()>k:assert R>d**k
print('exact binary rate checks',1968)
