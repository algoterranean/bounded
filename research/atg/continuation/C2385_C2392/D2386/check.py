"""Actual historical raw verifier vs signed-incidence alternate and fair numeric schedule."""
from pathlib import Path
import sys,itertools,random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as P
N=P.N

def incidence(Fm):
 F=P.unmark(Fm)
 if F is None or len(F)%3:return None
 ts=[4*F[i]+2*F[i+1]+F[i+2] for i in range(0,len(F),3)]
 n=max(1,len(F));rows=set();pos=set();neg=set();i=0
 while i<len(ts):
  if ts[i]!=0:return None
  r=i;rows.add(r);i+=1
  while i<len(ts) and ts[i]!=1:
   if ts[i] not in (2,3):return None
   sign=ts[i];i+=1;a=i
   while i<len(ts) and ts[i]==4:i+=1
   if i==a or i>=len(ts) or ts[i]!=5:return None
   j=i-a-1
   (pos if sign==2 else neg).add((r,j));i+=1
  if i>=len(ts):return None
  i+=1
 # explicit rectangular plane bits, bounded by paid raw width N^2
 active=bytearray(int(r in rows) for r in range(n))
 plus=bytearray(n*n);minus=bytearray(n*n)
 for r,j in pos:plus[r*n+j]=1
 for r,j in neg:minus[r*n+j]=1
 width=max((j+1 for r,j in pos|neg),default=0)
 return n,active,plus,minus,width

def matrix_sat(m,w):
 n,r,p,q,d=m
 if len(w)!=n:return False
 return all(not r[i] or any(p[i*n+j] and w[j] or q[i*n+j] and not w[j] for j in range(n)) for i in range(n))

rng=random.Random(2386);forms=[(),((),),(( (0,1),(0,0) ),),(((5,1),),)]
for _ in range(750):
 forms.append(tuple(tuple((rng.randrange(4),rng.randrange(2)) for _ in range(rng.randrange(5))) for __ in range(rng.randrange(5))))
stats=dict(raw_forms=0,assignments=0,reverse_pads=0,malformed=0,scheduled=0,term_support_checks=0)
for f in forms:
 F=N.encode_formula(f);m=incidence(P.mark(F));assert m is not None
 n,_,_,_,d=m
 for w in itertools.product(range(2),repeat=d):
  old=N.raw_verify(F,w);w0=list(w)+[0]*(n-d)
  assert bool(old)==matrix_sat(m,w0)
  stats['assignments']+=1
  w1=list(w)+[rng.randrange(2) for _ in range(n-d)]
  assert matrix_sat(m,w1)==bool(N.raw_verify(F,w1[:d]))
  stats['reverse_pads']+=1
 stats['raw_forms']+=1
for tokens in ((1,),(0,), (0,2,5,1),(0,2,4,1),(0,2,4,5),(0,7,1),(0,2,4,5,1,1)):
 F=tuple(b for t in tokens for b in N.bits(t,3))
 assert incidence(P.mark(F)) is None
 assert not any(N.raw_verify(F,w) for d in range(5) for w in itertools.product(range(2),repeat=d))
 stats['malformed']+=1

# Test real reserved numeric advice structure. Tuple fields mix numbers and
# marked words. Synthetic ambient truth-vector predicates ONLY control
# scheduler ordering; they are not claimed as actual solver proof sources.
meta=[31,17,4,22,2,3,48,7,5];T=48
support=[rng.randrange(100) for _ in range(75)]
slots=[]
for j,bound in enumerate(support):slots.append(max(slots[-1]+1 if slots else 0,bound))
def combine(a,i):return meta[i] if i<len(meta) else a[i-len(meta)] if i-len(meta)<len(a) else 0
def evaluate(j,a):
 vals=[combine(a,k) for k in range(support[j])]
 return tuple(vals[-4:]),bytes([sum(vals)%2,len(vals)%2,1])
def yes(p,code,v):
 vals,w=code
 return (v+sum(vals)+sum(w)+p)%7<3
def boundary(p,c):
 if not yes(p,c,0):return 0
 if yes(p,c,T):return T
 return next(v for v in range(1,T+1) if yes(p,c,v-1) and not yes(p,c,v))
a=[];snap={}
for k in range(max(slots)+1):
 if k in slots:
  j=slots.index(k);snap[j]=evaluate(j,a);v=boundary(j%3,snap[j])
 else:v=0
 a.append(v)
assert all(0<=x<=T for x in meta+a)
for j,k in enumerate(slots):
 c=evaluate(j,a);assert c==snap[j];v=a[k]
 assert (v==0 and not yes(j%3,c,0)) or (v==T and yes(j%3,c,T)) or (0<v<=T and yes(j%3,c,v-1) and not yes(j%3,c,v))
 assert combine(a,len(meta)+k)==v and support[j]<=k
 stats['scheduled']+=1;stats['term_support_checks']+=support[j]
print(stats)
