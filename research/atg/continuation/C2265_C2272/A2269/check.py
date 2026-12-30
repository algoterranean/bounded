from pathlib import Path
from itertools import product
import random
cont=Path(__file__).resolve().parents[2]
p=(cont/'C2177_C2184/ROOT2183/check.py').resolve();D={'__file__':str(p)};exec(p.read_text().split('rng=random.Random(2183)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
def rows(F):
 n=width(F);C=dec(F);out=[]
 for x in product((0,1),repeat=n):
  bad=[j for j,c in enumerate(C) if not any(x[i]==b for i,b in c)]
  if not bad:return None
  out.append(bad[0])
 return tuple(out)
def leaf(code,F,p):
 C=dec(F)
 if code==0:return () in C
 if code==1:
  U={c[0] for c in C if len(c)==1};return any((v,1-b) in U for v,b in U)
 if code==2:
  n=width(F)
  return len(p)==(1<<n) and all(0<=j<len(C) and not any(x[i]==b for i,b in C[j]) for j,x in zip(p,product((0,1),repeat=n)))
 raise ValueError('leaf')
def run(code,F,p):
 stack=[];trace=[]
 for c in code:
  if c in (0,1,2):v=leaf(c,F,p)
  elif c in (3,4) and len(stack)>=2:
   b=stack.pop();a=stack.pop();v=(a or b) if c==3 else (a and b)
  else:return None
  stack.append(bool(v));trace.append(bool(v))
 return (stack[0],tuple(trace)) if len(stack)==1 else None
def U(code,pi,F,p,trace):
 if tuple(pi)!=tuple(code):return False
 q=run(code,F,p)
 return q is not None and q==(True,tuple(trace))
rng=random.Random(2269);cases=[(),((),),(((0,1),),((0,0),))]
for _ in range(64):
 n=rng.randrange(1,4)
 cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,5))))
codes=[(0,),(1,),(2,),(0,1,3),(1,2,3),(0,2,4),(0,1,3,2,3)]
checks=acc=bad=0
for C in cases:
 F=enc(C);truth=any(Q.val(F,mark(x)) for x in product((0,1),repeat=width(F)));p0=rows(F);assert (p0 is None)==truth
 for code in codes:
  for p in ((),p0 or (),(-1,)* (1<<width(F))):
   v,tr=run(code,F,p)
   got=U(code,code,F,p,tr);assert got==v and not (got and truth);checks+=1;acc+=int(got)
   assert not U(code,code+(0,),F,p,tr);bad+=1
   assert not U(code,code,F,p,tr[:-1]+(not tr[-1],));bad+=1
  if not truth:
   v,tr=run((2,),F,p0);assert U((2,),(2,),F,p0,tr)
print('actual raw proof-certified toy verifier',checks,'checks',acc,'accepted',bad,'proof/trace mutations')
p=(cont/'C2233_C2240/A2237/check.py').resolve();E={'__file__':str(p)};exec(p.read_text().split('rng=random.Random(2237)')[0],E)
A=E['make'](2,[0,1,2],1);w=E['pack'](2,[0,1,2],1,[3],[(0,r^3) for r in (0,1,2)]);assert Q.val(A,w)
for code in codes:
 v,tr=run(code,A,());assert not U(code,code,A,(),tr)
print('genuine raw bank entry',len(codes),'absolute checker rejections')
