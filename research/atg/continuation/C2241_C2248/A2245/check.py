from pathlib import Path
from itertools import product,combinations
import random
p=Path(__file__).resolve().parents[2]/'C2177_C2184/ROOT2183/check.py';D={'__file__':str(p.resolve())};exec(p.read_text().split('rng=random.Random(2183)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
def oh(L):return [tuple((i,1) for i in L)]+[((i,0),(j,0)) for a,i in enumerate(L) for j in L[a+1:]]
def build(t,q,S,c):
 b=t*q;off=1+b*c;step=c+t+1+b;C=[((0,0),(0,1))]
 for j,s in enumerate(S):
  start=off+j*step;sel=list(range(start,start+c));br=list(range(start+c,start+c+t+1));p0=br[-1]+1
  C+=oh(sel)+oh(br)
  for k in range(t):
   C.extend(((br[k+1],0),(p0+e,0)) for e in range(b))
  for i in range(c):
   for k in range(t):
    for e in range(k*q,(k+1)*q):
     x=1+i*b+e;C.append(((sel[i],0),(br[k+1],0),(x,(s>>e)&1)))
   for e in range(b):
    x=1+i*b+e;y=p0+e
    for u in (0,1):C.append(((sel[i],0),(br[0],0),(x,1-u),(y,u^((s>>e)&1))))
 return enc(C)
def pack(t,q,S,c,z,ans):
 b=t*q;z=list(z)+[0]*(c-len(z));assert len(z)==c
 data=[0]+[(v>>e)&1 for v in z for e in range(b)]
 for i,k,p in ans:data += [int(i==l) for l in range(c)]+[int(k==l) for l in range(t+1)]+[(p>>e)&1 for e in range(b)]
 return mark(data)
def unpack(t,q,S,c,w):
 b=t*q;x=raw.unmark(w);z=[sum(x[1+i*b+e]<<e for e in range(b)) for i in range(c)]
 ans=[];off=1+b*c;step=c+t+1+b
 for j,s in enumerate(S):
  k=off+j*step;i0=x[k:k+c];k0=x[k+c:k+c+t+1];p0=k+c+t+1;assert sum(i0)==sum(k0)==1
  ans.append((i0.index(1),k0.index(1),sum(x[p0+e]<<e for e in range(b))))
 return z,ans
def easy(t,q,S,c):
 S0=sorted(set(S));assert len(S0)<=t*c;z=[];lookup={}
 for j in range(0,len(S0),t):
  block=S0[j:j+t];v=0
  for k,s in enumerate(block):
   mask=((1<<q)-1)<<(k*q);v|=s&mask;lookup[s]=(len(z),k+1,0)
  z.append(v)
 return z,[lookup[s] for s in S]
def cover(t,q,R,a,S,c,ds):
 U=sorted(set(R)-{s^d for s in S for d in ds})
 return U if len(ds)*c+(len(U)+t-1)//t<=a else None
def translate(t,q,R,a,S,c,ds,w):
 U=cover(t,q,R,a,S,c,ds);assert U is not None
 assert Q.val(left(build(t,q,S,c)),w)
 z,ans=unpack(t,q,S,c,mark(raw.unmark(w)[1:]))
 zz=[v^d for d in ds for v in z];lookup={}
 for j,d in enumerate(ds):
  for s,(i,k,p) in zip(S,ans):lookup.setdefault(s^d,(j*c+i,k,p))
 ez,eu=easy(t,q,U,(len(U)+t-1)//t)
 for u,(i,k,p) in zip(U,eu):lookup[u]=(len(zz)+i,k,p)
 zz+=ez;out=pack(t,q,R,a,zz,[lookup[r] for r in R]);assert Q.val(build(t,q,R,a),out)
 return out
def et(t,q,x):return any(((x>>(k*q))&((1<<q)-1))==0 for k in range(t))
comb=bad=0
for t,q in ((2,2),(3,2)):
 b=t*q
 for S in combinations(range(1<<b),t):
  z,ans=easy(t,q,list(S),1)
  assert all(et(t,q,s^z[0]) for s in S);comb+=1
 S=[sum(j<<(k*q) for k in range(t)) for j in range(t+1)]
 assert max(sum(et(t,q,s^z) for s in S) for z in range(1<<b))==t;bad+=1
print('universal translate controls',comb,'sharp block obstructions',bad,flush=True)
rng=random.Random(2245);pos=trans=reject=0;largest=0
for t,q in ((2,2),(3,2)):
 b=t*q;c=1
 for _ in range(3):
  S=rng.sample(range(1<<b),t);z,ans=easy(t,q,S,c);src=pack(t,q,S,c,z,ans);F=left(build(t,q,S,c))
  assert Q.val(F,mark((0,)+raw.unmark(src)));pos+=1
  ds=[rng.randrange(1<<b)];R=sorted({s^d for s in S for d in ds});unused=list(set(range(1<<b))-set(R));R+=rng.sample(unused,t);a=2
  assert cover(t,q,R,a-1,S,c,ds) is None;reject+=1
  translate(t,q,R,a,S,c,ds,mark((0,)+raw.unmark(src)));trans+=1
  pads=[rng.randrange(1<<b)];hard=pack(t,q,S,c,pads,[(0,0,s^pads[0]) for s in S])
  translate(t,q,R,a,S,c,ds,mark((0,)+raw.unmark(hard)));trans+=1
  largest=max(largest,len(F),len(build(t,q,R,a)))
print('actual raw sparse easy-set',pos,'positives',trans,'transports',reject,'over-budget rejects','max bits',largest)
def match(t,q,S,c,pins):
 M=(1<<q)-1;adj=[]
 for s in S:
  adj.append([i*t+k for i in range(c) for k in range(t) if all(i2!=i or e//q!=k or ((s>>e)&1)==u for (i2,e),u in pins.items())])
 owner={}
 def aug(j,seen):
  for l in adj[j]:
   if l in seen:continue
   seen.add(l)
   if l not in owner or aug(owner[l],seen):owner[l]=j;return True
  return False
 if not all(aug(j,set()) for j in range(len(S))):return None
 z=[0]*c
 for (i,e),u in pins.items():z[i]|=u<<e
 for l,j in owner.items():
  i,k=divmod(l,t);mask=M<<(k*q);z[i]=(z[i]&~mask)|(S[j]&mask)
 return z
def valid(t,q,S,z,pins):
 return all((z[i]>>e)&1==u for (i,e),u in pins.items()) and all(any(((s^v)>>(k*q))&((1<<q)-1)==0 for v in z for k in range(t)) for s in S)
rng=random.Random(2245);yes=no=0
for _ in range(200):
 t=q=c=2;L=list(range(4));rng.shuffle(L);S=[i|(L[i]<<2) for i in range(rng.randrange(1,5))]
 pins={(i,e):rng.randrange(2) for i in range(c) for e in range(t*q) if rng.randrange(2)}
 out=match(t,q,S,c,pins);brute=any(valid(t,q,S,z,pins) for z in product(range(1<<(t*q)),repeat=c))
 assert (out is not None)==brute
 if out is not None:assert valid(t,q,S,out,pins);yes+=1
 else:no+=1
print('pinned shared-pad matching exact vs brute force',yes,no)
