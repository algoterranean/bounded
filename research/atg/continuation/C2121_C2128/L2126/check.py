"""Restricted adaptive address-image dictionaries and untouched-rank pivots.
Native toy block traces and historical raw truth, not new hard-sign compiler."""
from pathlib import Path
import importlib.util,sys,itertools,random
from functools import lru_cache
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2126',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
native=raw.N;rng=random.Random(2126)
stats=dict(rank_reserves=0,heavy_touched=0,pivot_corrections=0,unchanged_touched=0,
           native_traces=0,native_steps=0,restricted_dictionaries=0,
           adaptive_reads=0,dictionary_entries=0,exact_replays=0,
           global_image=0,conditional_image=0,raw_truth_checks=0)
def dot(a,b):return (a&b).bit_count()%2
def rank(rows):
 p={}
 for a in rows:
  while a:
   j=a.bit_length()-1
   if j in p:a^=p[j]
   else:p[j]=a;break
 return len(p)
def separating(xs,L):
 S=[];mask=0
 while len({x&mask for x in xs})<len(xs):
  old={}
  for x in xs:
   v=x&mask
   if v in old:
    j=(x^old[v]).bit_length()-1
    assert 0<=j<L and j not in S;S.append(j);mask|=1<<j;break
   old[v]=x
 assert len(S)<=len(xs)-1
 return set(S)
def M(L,r):return [sum(1<<i for i in s) for k in range(r) for s in itertools.combinations(range(L),k)]
def row(x,mons):return sum(1<<i for i,v in enumerate(mons) if x&v==v)
def rep(v,h):return sum(((1<<h)-1)<<(j*h) for j in range(v.bit_length()) if v>>j&1)
for _ in range(360):
 L=rng.randrange(2,10);r=rng.randrange(1,5);h=rng.randrange(1,4);k=min(r,1<<L)
 xs=rng.sample(range(1<<L),k);S=separating(xs,L);mons=M(L,r)
 reserve=[]
 sm=sum(1<<j for j in S)
 for j,v in enumerate(mons):
  if v&sm==v:reserve.append(j*h+rng.randrange(h))
 N=len(mons)*h;rows=[rep(row(x,mons),h) for x in xs]
 cols=lambda I:[sum(((w>>i)&1)<<j for j,w in enumerate(rows)) for i in I]
 assert rank(cols(reserve))==k
 stats['rank_reserves']+=1
 touched=set(range(N))-set(reserve)
 if len(touched)>=h:stats['heavy_touched']+=1
 piv=[]
 for i in reserve:
  if rank(cols(piv+[i]))>len(piv):piv.append(i)
 assert len(piv)==k and not set(piv)&touched
 z=rng.getrandbits(N);target=rng.randrange(1<<k);sol=None
 base=z&~sum(1<<i for i in piv)
 for p in range(1<<k):
  zh=base|sum(((p>>j)&1)<<i for j,i in enumerate(piv))
  if sum(dot(w,zh)<<j for j,w in enumerate(rows))==target:
   assert sol is None;sol=zh
 assert sol is not None
 assert all((z>>i&1)==(sol>>i&1) for i in touched)
 stats['pivot_corrections']+=1;stats['unchanged_touched']+=len(touched)
# Genuine small prior native deterministic runs, seed-specialized to
# output a bit stream. Observable trace field is actual emitted bit on
# each real transition. No claim of hard evaluation for these controls.
@lru_cache(None)
def trace(j,s):
 R=random.Random(100*j+s);bits=tuple(R.getrandbits(1) for _ in range(64))
 code=native.constant_output(bits);q,rows=native.parse(code,2)
 m=native.Machine((),2,q,lambda z,a,w:rows[native.scan_index(z,a,w)])
 out=[]
 while m.s<q:
  m.step();out.append(m.out[-1])
 assert tuple(out)==bits and m.s==q;stats['native_traces']+=1;stats['native_steps']+=m.t
 return tuple(out)
def read_actual(seeds,tag,a):
 j,k=tag
 if j==k:return trace(j,seeds[j])[a]
 return trace(j,seeds[j])[a] ^ (trace(k,seeds[k])[(a^seeds[k])%64]&1)
pool=[raw.encode((((0,1),),)),raw.encode((((0,1),),((0,0),))),raw.encode((((1,0),),)),raw.encode(((),))]
def true(F):
 C=raw.parse(F);n=raw.width(C)
 return any(raw.verify(F,raw.mark(w)) for w in itertools.product((0,1),repeat=n))
for _ in range(12):
 base=[rng.randrange(64) for _ in range(4)];J={0,1};i=rng.choice(list(J));dicts={};traces=[]
 # Actual request address = own nonpivot seed anchor XOR a rank≤2
 # correction of pivot seed, guessed compact witness and prior read.
 def transcript(s,guess,read):
  obs=0;out=[]
  for t in range(3):
   j=2+((s[i]^guess^obs^t)&1);k=2+((guess+t)&1);tag=(j,k)
   a=s[j]^(((s[i]&1)^obs)&1)^((((guess>>t)&1)^((s[i]>>1)&1))<<1)
   assert not J.intersection(tag)
   v=read(s,tag,a);obs=v
   out.append((tag,a,v,true(pool[(v+guess+t)%4])))
  return tuple(out)
 for v in range(64):
  s=base.copy();s[i]=v
  for guess in range(8):
   def reader(s,tag,a):
    val=read_actual(s,tag,a);key=(tag,a)
    assert dicts.get(key,val)==val;dicts[key]=val;stats['adaptive_reads']+=1
    return val
   ts=transcript(s,guess,reader);traces.append((s,guess,ts));stats['raw_truth_checks']+=len(ts)
 assert len(dicts)<=4*4 # four tags, only 4 addresses for each fixed anchor
 for s,guess,ts in traces:
  assert transcript(s,guess,lambda _,tag,a:dicts[tag,a])==ts
  stats['exact_replays']+=1
 stats['restricted_dictionaries']+=1;stats['dictionary_entries']+=len(dicts)
# Global address image can be full 2^b despite per-fixed-anchor correction
# image of 2^k. Check actual offset sets independently, not trace length.
for b in range(2,15):
 k=min(2,b);full=set()
 for anchor in range(1<<b):
  image={anchor^v for v in range(1<<k)};assert len(image)==1<<k;full|=image
 assert len(full)==1<<b
 stats['global_image']+=len(full);stats['conditional_image']+=1<<k
print(stats)
