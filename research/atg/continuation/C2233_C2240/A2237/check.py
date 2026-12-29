from pathlib import Path
from itertools import product
import random
p=Path(__file__).resolve().parents[2]/'C2177_C2184/ROOT2183/check.py';D={'__file__':str(p.resolve())};exec(p.read_text().split('rng=random.Random(2183)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
def make(b,S,c):
 C=[((0,0),(0,1))];off=1+b*c
 for j,s in enumerate(S):
  sel=off+j*(c+b);p0=sel+c
  C.append(tuple((sel+i,1) for i in range(c)))
  C.extend(((sel+i,0),(sel+k,0)) for i in range(c) for k in range(i+1,c))
  for i in range(c):
   for k in range(b):
    x=1+b*i+k;y=p0+k;r=(s>>k)&1
    for u in (0,1):
     C.append(((sel+i,0),(x,1-u),(y,u^r)))
 return enc(C)
def unpack(b,S,c,w):
 x=raw.unmark(w);assert x is not None
 z=[sum(x[1+b*i+k]<<k for k in range(b)) for i in range(c)]
 ans=[];off=1+b*c
 for j,s in enumerate(S):
  sel=off+j*(c+b);v=x[sel:sel+c];assert sum(v)==1
  ans.append((v.index(1),sum(x[sel+c+k]<<k for k in range(b))))
 return z,ans
def pack(b,S,c,z,ans):
 z=list(z)+[0]*(c-len(z));assert len(z)==c and len(ans)==len(S)
 x=[0]+[v>>k&1 for v in z for k in range(b)]
 for i,p in ans:x += [int(i==q) for q in range(c)]+[p>>k&1 for k in range(b)]
 return mark(x)
def easy(b,S,c):
 keys=sorted(set(S));assert len(keys)<=c
 return pack(b,S,c,keys,[(keys.index(s),0) for s in S])
def cover(b,R,a,S,c,ds):
 if len(set(ds))!=len(ds) or any(not 0<=d<1<<b for d in ds):return None
 if any(not 0<=s<1<<b for s in R+S) or min(a,c,b)<1 or not R or not S:return None
 U=sorted(set(R)-{s^d for s in S for d in ds})
 return U if len(ds)*c+len(U)<=a else None
def receipt(b,R,a,S,c,ds,F,A):
 U=cover(b,R,a,S,c,ds)
 return U is not None and F==left(make(b,S,c)) and A==make(b,R,a)
def project(b,R,a,S,c,ds,F,A,w):
 assert receipt(b,R,a,S,c,ds,F,A) and Q.val(F,w)
 U=cover(b,R,a,S,c,ds);z,ans=unpack(b,S,c,mark(raw.unmark(w)[1:]))
 zz=[p^d for d in ds for p in z]+U;lookup={}
 for t,d in enumerate(ds):
  for j,s in enumerate(S):
   i,p=ans[j];lookup.setdefault(s^d,(t*c+i,p))
 lookup.update({u:(len(ds)*c+k,0) for k,u in enumerate(U)})
 out=pack(b,R,a,zz,[lookup[r] for r in R]);assert Q.val(A,out)
 return out
rng=random.Random(2237);trans=reject=pos=0;largest=0
for b in (3,5,6):
 for _ in range(12):
  c=rng.randint(1,3);S=list(range(c+2));ds=rng.sample(range(1<<b),2);R=sorted({s^d for s in S for d in ds});R+=rng.sample(range(1<<b),2);a=2*c+len(set(R)-{s^d for s in S for d in ds})
  F=left(make(b,S,c));A=make(b,R,a);assert receipt(b,R,a,S,c,ds,F,A)
  assert not receipt(b,R,a,S,c,ds,F,make(b,R,a+1));reject+=1
  assert cover(b,R,a-1,S,c,ds) is None;reject+=1
  assert not receipt(b,R,a,S,c,ds+ds,F,A);reject+=1
  largest=max(largest,len(F),len(A))
  for k in range(6):
   z=[rng.randrange(1<<b) for _ in range(c)];idx=[rng.randrange(c) for s in S]
   w=pack(b,S,c,z,[(i,s^z[i]) for s,i in zip(S,idx)])
   project(b,R,a,S,c,ds,F,A,mark((0,)+raw.unmark(w)));trans+=1
  S2=R[:c];W=easy(b,S2,c);assert Q.val(left(make(b,S2,c)),mark((0,)+raw.unmark(W)));pos+=1
print('actual raw Furer-index toy',trans,'transports',reject,'rejects',pos,'easy positives','max bits',largest)
