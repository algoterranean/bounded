from pathlib import Path
from itertools import product
p=Path(__file__).resolve().parents[2]/'C2177_C2184/ROOT2183/check.py';D={'__file__':str(p.resolve())};exec(p.read_text().split('rng=random.Random(2183)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
perm=(5,2,7,0,3,6,1,4)
def bits(x):return tuple(x>>i&1 for i in range(3))
def num(w):return sum(b<<i for i,b in enumerate(w))
def preimage_formula(y):
 return enc(tuple(tuple((i,b^1) for i,b in enumerate(bits(x))) for x in range(8) if perm[x]!=y))
def canonical(F):return tuple(sorted(tuple(sorted(c)) for c in dec(F)))
def flipped(F,o):return enc(tuple(tuple((v,b^(o>>v&1)) for v,b in c) for c in dec(F)))
def receipt(A,F,J,o):
 return 0<=o<8 and left(F)==J and canonical(flipped(F,o))==canonical(A)
def decoder(A,F,J,o,w):
 assert receipt(A,F,J,o) and Q.val(J,mark(w))
 assert w[0]==0
 x=num(w[1:])^o;assert Q.val(A,mark(bits(x)))
 return x
def sampler(y1,y2,r):
 # Diagnostic tiny inverse lookup; NOT a feasible sampler for a real OWF.
 x1=perm.index(y1);x2=perm.index(y2)
 if r<2:return 'witness',(0,)+bits(x2)
 if r==2:return 'receipt',x1^x2
 return 'fail',None
pW=pR=succF=succA=mutations=checks=0
for x1,x2,r in product(range(8),range(8),range(4)):
 y1,y2=perm[x1],perm[x2];A,F=preimage_formula(y1),preimage_formula(y2);J=left(F)
 assert Q.val(A,mark(bits(x1))) and Q.val(F,mark(bits(x2))) and Q.val(J,mark((0,)+bits(x2)))
 tag,c=sampler(y1,y2,r)
 if tag=='witness' and Q.val(J,mark(c)):
  pW+=1
  z=num(c[1:]);assert perm[z]==y2;succF+=1
 if tag=='receipt' and receipt(A,F,J,c):
  pR+=1
  z=decoder(A,F,J,c,(0,)+bits(x2));assert perm[z]==y1;succA+=1
  assert not receipt(A,F,J,c^1);mutations+=1
 checks+=1
assert (pW,pR,succF,succA)==(128,64,128,64)
print('actual raw two-challenge controls',checks,'witness/receipt',pW,pR,'two inverter success',succF,succA,'mixed probability',(succF+succA)/(2*checks),'bad offsets rejected',mutations)
