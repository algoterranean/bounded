"""Exact finite rewrite and local computation-trace consistency tests.
Historical marked raw Val; synthetic Q records and small deterministic machine, not hard function experiment."""
from pathlib import Path
import importlib.util,sys,itertools,random,hashlib
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('raw2127',p)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(2127)
pool=list(dict.fromkeys([raw.encode(()),raw.encode(((),))]+
 [raw.encode(C) for i in range(2) for b in (0,1) for C in [(((i,b),),),(((i,b),),((i,1-b),))]]))
def witnesses(F):
 C=raw.parse(F);assert C is not None
 return [raw.mark(x) for x in itertools.product((0,1),repeat=raw.width(C)) if raw.verify(F,raw.mark(x))]
W={F:witnesses(F) for F in pool}
def val(F,w):return w is not None and raw.verify(F,w)
def tag(F,b):return hashlib.sha256(repr((F,b)).encode()).hexdigest()[:8]
allsub=[None]+list(dict.fromkeys(w for ws in W.values() for w in ws))
def ok(q,z):
 F,sub=q;sign,w,core=z
 if core!=tag(F,sign):return False
 if sign!=bool(W[F]):return False
 return val(F,w) if sign else w is None and not val(F,sub)
matches=valid_prefix=invalid_prefix=changed=0
for c in range(90):
 # Fixed ordinary toy source uses prior valid-prefix check as a guard.
 def w(path,truth_guard):
  def h(z):return int(hashlib.sha256(repr(z).encode()).hexdigest()[:8],16)
  data=tuple((b,w) for b,w,_ in path)
  if not truth_guard:data=path # actual private dependency on invalid prefixes
  j=h((c,data))%len(pool);k=h((data,c))%len(allsub)
  return pool[j],allsub[k]
 def run(path,modified):
  good=True;used=[]
  for i,z in enumerate(path):
   q=w(path[:i],True if modified else good)
   if good:used.append(q)
   good=good and ok(q,z)
  return good,used
 # Build a small mixed sequence pool from actual raw positive/negative and corrupt replies.
 options=[(b,ws[0] if b else None,tag(F,b)) for F,ws in W.items() for b in (bool(ws),)]
 options += [(False,None,'bad'),(True,None,'bad')]
 # Add genuine replies adaptively to avoid only vacuous invalid prefixes.
 for depth in range(4):
  p=()
  for i in range(depth):
   q=w(p,True);F,sub=q;b=bool(W[F]);z=(b,W[F][0] if b else None,tag(F,b));assert ok(q,z);p+=(z,)
  h,qs=run(p,False);h2,qs2=run(p,True);assert h and h2 and qs==qs2
  valid_prefix+=1
 for p in itertools.product(options,repeat=3):
  a,qs=run(p,False);b,qs2=run(p,True);assert a==b and qs==qs2
  matches+=1
  if a:valid_prefix+=1
  else:
   invalid_prefix+=1
   if w(p,False)!=w(p,True):changed+=1
# Toy deterministic padded tape machine. Header=(head, accumulator, terminal);
# at one read per step flip the scanned bit and XOR old bit into accumulator.
def step(header,tape):
 h,a,term=header;n=len(tape);nt=list(tape)
 if term:return header,tuple(nt)
 if h==n:return (h,a,True),tuple(nt)
 b=tape[h];nt[h]=1-b
 return (h+1,a^b,False),tuple(nt)
def trace(s):
 H=[(0,0,False)];A=[tuple(s)];T=len(s)+3
 for _ in range(T):
  h,a=step(H[-1],A[-1]);H.append(h);A.append(a)
 return H,A
def bad(s,b,H,A):
 T=len(s)+3;n=len(s)
 out=[]
 if H[0]!=(0,0,False):out.append(('init-header',0))
 for i in range(n):
  if A[0][i]!=s[i]:out.append(('init-cell',i))
 if H[T][2]!=True or H[T][1]!=b:out.append(('terminal',T))
 for t in range(T):
  h,a,term=H[t]
  if not(0<=h<=n and a in (0,1) and type(term)==bool):
   out.append(('header',t));continue
  next_h,next_a=step(H[t],A[t])
  if H[t+1]!=next_h:out.append(('next-header',t))
  for i in range(n):
   if A[t+1][i]!=next_a[i]:out.append(('next-cell',t,i))
 return out
trace_cases=wrong=local_found=random_mut=0
for n in range(1,8):
 for s in itertools.product((0,1),repeat=n):
  H,A=trace(s);truth=H[-1][1];assert not bad(s,truth,H,A)
  for b in (0,1):
   HH=list(H);AA=list(A)
   if b!=truth:HH[-1]=(HH[-1][0],b,True)
   v=bad(s,b,HH,AA)
   assert bool(v)==(b!=truth)
   trace_cases+=1;wrong+=b!=truth
   if v:assert v[0][0] in ('next-header','terminal');local_found+=1
   if b!=truth:
    for _ in range(3):
     hh=HH.copy();aa=AA.copy();t=rng.randrange(len(H)-1);i=rng.randrange(n)
     ar=list(aa[t]);ar[i]^=1;aa[t]=tuple(ar)
     assert bad(s,b,hh,aa);random_mut+=1
print('guarded source sequences',matches,'valid',valid_prefix,'invalid',invalid_prefix,'private divergence invalid',changed)
print('candidate trace sign cases',trace_cases,'wrong sign',wrong,'local violations',local_found,'wrong mutated traces',random_mut)
# One-sided correct-region discrepancy magnitude exactly half its probability.
for n in range(51):
 for flag in (0,1):
  pair=n if flag else 0
  assert abs(2*pair-n)==n
print('one-sided mass identities',102)
# Hidden polynomial fingerprint with field GF(32), modulus x^5+x^2+1.
def gmul(a,b,t=5,mod=0b100101):
 z=0
 while b:
  if b&1:z^=a
  b>>=1;a<<=1
  if a&(1<<t):a^=mod
 return z
def fp(word,a):
 z=1
 for bit in reversed(word):z=gmul(z,a)^bit
 return z
def parity(n):return n.bit_count()&1
def rank(rows):
 D={}
 for v in rows:
  while v:
   k=v.bit_length()-1
   if k not in D:D[k]=v;break
   v^=D[k]
 return len(D)
words=[w for n in range(4) for w in itertools.product((0,1),repeat=n)]
mono=[0]+[1<<i for i in range(5)]+[(1<<i)|(1<<j) for i in range(5) for j in range(i+1,5)]
def row(x):return sum(1<<i for i,v in enumerate(mono) if x&v==v)
fp_pairs=fp_triples=fp_rows=0
for x,y in itertools.combinations(words,2):
 cnt=sum(fp(x,a)==fp(y,a) for a in range(32))
 assert cnt<=max(len(x),len(y))
 fp_pairs+=1
for W in itertools.combinations(words,3):
 good=0
 for a in range(32):
  vals=[fp(w,a) for w in W]
  if len(set(vals))<len(W):continue
  assert rank(map(row,vals))==3
  good+=1;fp_rows+=1
 assert good>=32-3*3 and good>=16
 fp_triples+=1
# Reserve choices independent of fixed touched-block sets; uniform latent XOR.
reserve_cases=latent_checks=0
for ell in range(1,4):
 G=4;B=ell+1
 reserve_choices=list(itertools.product(range(B),repeat=G))
 for _ in range(50):
  touched=set(rng.sample(range(G*B),rng.randrange(ell+1)))
  good=[R for R in reserve_choices if not any(j*B+R[j] in touched for j in range(G))]
  assert len(good)*B>=len(reserve_choices)
  R=good[0];fixed=[rng.randrange(2) for _ in range(G*B)]
  seen=set()
  for z in itertools.product((0,1),repeat=G):
   vals=fixed.copy()
   for j in range(G):vals[j*B+R[j]]=z[j]
   assert all(vals[i]==fixed[i] for i in touched)
   seen.add(tuple(sum(vals[j*B:(j+1)*B])%2 for j in range(G)))
  assert len(seen)==2**G
  reserve_cases+=1;latent_checks+=len(seen)
print('hidden GF32 fingerprint pairs',fp_pairs,'triples',fp_triples,'collision-free rank rows',fp_rows)
print('reserve-copy cases',reserve_cases,'uniform latent vectors',latent_checks)
