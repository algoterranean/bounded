"""Actual marked raw CNF wrapper/projection controls; finite truth oracle is diagnostic only."""
from pathlib import Path
import sys,itertools,random
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(root/'C1505_C1512/A1510'))
import closure2sat as raw
def enc(C):return bytes(raw.encode(tuple(tuple(c) for c in C)))
def mark(x):return bytes(raw.mark(tuple(x)))
def dec(F):
 C=raw.parse(F);assert C is not None;return C
def width(F):return raw.width(dec(F))
def allw(F):return itertools.product((0,1),repeat=width(F))
def sol(F):return [x for x in allw(F) if Q.val(F,mark(x))]
def wrapper(F):
 # Fresh first variable 0. Tautological clause keeps it represented even if G is empty.
 C=dec(F)
 return enc((((0,0),(0,1)),)+tuple(((0,1),)+tuple((v+1,b) for v,b in c) for c in C))
def left(F):return enc(dec(wrapper(F))+(((0,0),),))
def restrict(F,p):
 return enc(dec(F)+tuple(((i,b),) for i,b in enumerate(p)))
def greedy(F,classify):
 p=[]
 if classify(F):return None
 for i in range(width(F)):
  p.append(int(classify(restrict(F,p+[0]))))
 return tuple(p) if Q.val(F,mark(p)) else None
def exactCert(F):return not sol(F)
def unitCert(F):
 C=dec(F)
 return () in C or bool({(v,1-b) for c in C if len(c)==1 for v,b in c}&{c[0] for c in C if len(c)==1})
rng=random.Random(2183)
nF=0;nChecks=0;neg=0;pos=0;unitMiss=0
cases=[(),((),),(((0,1),),((0,0),)),(((0,1),(1,0)),((0,0),(1,1)))]
for _ in range(80):
 n=rng.randrange(1,4)
 cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,6))))
for C in cases:
 G=enc(C);H=wrapper(G);J=left(G)
 assert width(H)==width(G)+1
 assert Q.val(H,mark((1,)+(0,)*width(G)))
 assert not Q.val(H,mark((1,)+(0,)*(width(G)+1)))
 for w in allw(G):
  assert Q.val(G,mark(w))==Q.val(J,mark((0,)+w))
  assert not Q.val(J,mark((1,)+w))
  nChecks+=2
 assert bool(sol(G))==bool(sol(J))
 c=lambda F:exactCert(left(F))
 assert c(G)==exactCert(G)
 found=greedy(G,c);ss=sol(G)
 assert found==(min(ss) if ss else None)
 if ss:pos+=1
 else:
  neg+=1
  if not unitCert(J):unitMiss+=1
 nF+=1
print('actual raw formulas',nF,'projection checks',nChecks,'positive',pos,'negative',neg,'unit-only coverage misses',unitMiss,'wrong-width rejects',nF)
