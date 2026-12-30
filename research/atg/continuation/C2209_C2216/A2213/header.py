from pathlib import Path
from itertools import product
p=Path(__file__).resolve().parents[2]/'C2177_C2184/ROOT2183/check.py';D={'__file__':str(p.resolve())};exec(p.read_text().split('rng=random.Random(2183)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
perm=(5,2,7,0,3,6,1,4)
def bits(x):return tuple(x>>i&1 for i in range(3))
def num(w):return sum(b<<i for i,b in enumerate(w))
def P(y):return enc(tuple(tuple((i,b^1) for i,b in enumerate(bits(x))) for x in range(8) if perm[x]!=y))
def decorate(y1,y2):
 H=tuple(raw.TAG1 if b else raw.TAG0 for b in bits(y2))+(raw.DELIM,)
 return enc(H+tuple(tuple((v+1,b) for v,b in c) for c in dec(P(y1))))
def decodeA(A):
 C=dec(A);h=[]
 for c in C:
  if c==raw.DELIM:break
  if c==raw.TAG0:h.append(0)
  elif c==raw.TAG1:h.append(1)
  else:return None
 if len(h)!=3 or C[3]!=raw.DELIM:return None
 body=C[4:]
 if any(v<1 for c in body for v,b in c):return None
 return num(h),enc(tuple(tuple((v-1,b) for v,b in c) for c in body))
def termF(A):
 z=decodeA(A)
 return None if z is None else left(P(z[0]))
def canonical(F):return tuple(sorted(tuple(sorted(c)) for c in dec(F)))
def flipped(F,o):return enc(tuple(tuple((v,b^(o>>v&1)) for v,b in c) for c in dec(F)))
def receipt(A,J,o):
 z=decodeA(A)
 return z is not None and 0<=o<8 and termF(A)==J and canonical(flipped(P(z[0]),o))==canonical(z[1])
def decoder(A,J,o,w):
 assert receipt(A,J,o) and Q.val(J,mark(w)) and w[0]==0
 u=(0,)+bits(num(w[1:])^o);assert Q.val(A,mark(u));return u
def sampler(A,r):
 # tiny exhaustive lookup diagnostic only, not real OWF sampler
 y2,F1=decodeA(A);x1=next(x for x in range(8) if Q.val(F1,mark(bits(x))));x2=perm.index(y2)
 if r<2:return 'witness',(0,)+bits(x2)
 if r==2:return 'receipt',x1^x2
 return 'fail',None
ans=[0,0,0,0,0];obs=set()
for x1,x2,r in product(range(8),range(8),range(4)):
 y1,y2=perm[x1],perm[x2];A=decorate(y1,y2);J=termF(A);obs.add(A)
 assert J==left(P(y2)) and Q.val(A,mark((0,)+bits(x1))) and Q.val(J,mark((0,)+bits(x2)))
 for a in (0,1):
  assert Q.val(A,mark((a,)+bits(x1)))
 tag,c=sampler(A,r)
 if tag=='witness':
  assert Q.val(J,mark(c));assert perm[num(c[1:])]==y2;ans[0]+=1
 if tag=='receipt':
  assert receipt(A,J,c);assert perm[num(decoder(A,J,c,(0,)+bits(x2))[1:])]==y1;ans[1]+=1
  assert not receipt(A,J,c^1);ans[2]+=1
 bad=enc((raw.DELIM,)+dec(A)[1:]);assert decodeA(bad) is None;ans[3]+=1
 ans[4]+=1
print('embedded independent challenge raw controls',len(obs),ans,'mixed inversion probability',(ans[0]+ans[1])/(2*ans[4]))
