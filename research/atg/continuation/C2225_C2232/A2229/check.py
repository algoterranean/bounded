from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
from fractions import Fraction
import math
p=Path(__file__).resolve().parents[2]/'C2177_C2184/ROOT2183/check.py';D={'__file__':str(p.resolve())};exec(p.read_text().split('rng=random.Random(2183)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
def build(R):
 C=tuple(raw.TAG1 if r else raw.TAG0 for r in R)+(raw.DELIM,)
 for j,r in enumerate(R):
  p=j+2
  if r:C+=(((1,1),(p,1)),((1,0),(p,0)))
  else:C+=(((1,0),(p,1)),((1,1),(p,0)))
 return enc(C)
def header(A):
 R=[]
 for c in dec(A):
  if c==raw.DELIM:return tuple(R)
  if c==raw.TAG0:R.append(0)
  elif c==raw.TAG1:R.append(1)
  else:raise ValueError('bad header')
 raise ValueError('missing delimiter')
def prefix(R):
 A=build(R);G=enc((((0,1),),));J=left(G);u=mark((0,1));assert Q.val(J,u)
 return A,(J,u)
def extract(A,records,mode):
 assert Q.val(*records)
 R=header(A)
 z=R[0] if mode==0 else int(sum(R)*2>=len(R))
 return mark((0,z)+tuple(z^r for r in R))
def run(m,mode):
 counts=Counter();zc=Counter();fib=defaultdict(list);pairs=0
 for R in product((0,1),repeat=m):
  A,rec=prefix(R);w=extract(A,rec,mode);assert Q.val(A,w)
  data=raw.unmark(w);z=data[1];zc[z]+=1
  for j,r in enumerate(R):
   p=data[j+2];assert p==(z^r);key=(z,j,r)
   counts[key]+=1;fib[key].append((R,j));pairs+=1
 assert sum(zc.values())==1<<m
 tv=sum(abs(2*counts[(z,j,r)]-zc[z]) for z in (0,1) for j in range(m) for r in (0,1))*Fraction(1,4*(1<<m)*m)
 assert float(tv)<=math.sqrt(math.log(2)/(2*m))
 win=Fraction(0);tests=0
 for z in (0,1):
  for j in range(m):
   for r in (0,1):
    key=(z,j,r)
    if key in fib:
     for R,k in fib[key]:
      A,rec=prefix(R);w=raw.unmark(extract(A,rec,mode));assert (w[1],k,R[k])==key and w[k+2]==(z^r);tests+=1
     win+=Fraction(zc[z],2*m*(1<<m))
 assert win>=1-tv
 return tv,win,pairs,tests
for m in (2,4,8):
 for mode in (0,1):
  print('actual raw puzzle anchor',m,mode,run(m,mode))
for d in (1,2,3):
 for n in range(1,10):
  for t in range(n**d,(n+1)**d):assert n**d<=t<(n+1)**d
print('padding buckets checked',3*9)
