from pathlib import Path
from itertools import product
import closure_r as C
import rado as R
import rado_core as G
src=Path('../../C2233_C2240/G2236/check.py').read_text()
assert Path('rado_core.py').read_text()==src.split('rng=random.Random(2236)')[0]+src[src.index('def encode(m,sets,mixed=False):'):src.index('E,parsed=yes();rc=0;')]
A=C.enc((((0,1),),))
# Genuine small affine family of vectors in dimension2.
sets=[(1,()),(0,(1,))]
U=C.radoE(2,sets,(0,1));assert U.c and C.verify(A,U.F,U.c)
assert U.F==C.mark(G.encode(2,sets)[0].raw())
rawchecks=mut=0
for a in (0,1):
 c,_=G.encode(2,sets);w=C.mark(c.assignment((a,)));assert not C.Q.val(U.F,w);rawchecks+=1
# Positive actual representative lift, no fabricated assignment.
V=C.radoE(2,[(1,()),(0,(2,))],choices=(0,1));assert C.Q.val(V.F,V.w)
# Original larger G2236 Hall-Rado family negative and actual sparse positives.
m,E=G.family(3,False);F=C.radoE(m,E,(0,1,2));assert F.c and C.verify(A,F.F,F.c)
m,E=G.family(3,True);W=C.radoE(m,E,choices=(0,0,3,0));assert W.w and C.Q.val(W.F,W.w)
# Actual rank certificate mutant descriptors and mismatched raw targets.
p=C.frames(C.raw.unmark(U.c))[0][4:];f=C.frames(p)
def rep(i,x):
 ff=f.copy();ff[i]=x;return b''.join(C.Q.frame(z) for z in ff)
bad=[p[:-1],p+b'\1',rep(0,b''),rep(2,b''),rep(2,bytes((0,0))),rep(3,b'\1'),rep(4,f[4][:-1]),rep(4,bytes((0,))*len(f[4])),rep(1,b'\1')]
for d in bad:assert R.checked_rado(d,len(U.F)) is None;mut+=1
assert not C.verify(A,V.F,U.c);mut+=1
# Rank-zero ambient span receipt is valid, despite zero-width coefficient field.
Z=C.radoE(1,[(0,())],(0,));assert Z.c and C.verify(A,Z.F,Z.c)
# Literal arbitrary suffix no variable shift: clause boundaries and exact bytes.
G0=C.enc((((0,1),(4,0)),))
X=C.prefixE(U,G0);assert C.verify(A,X.F,X.c)
assert C.raw.unmark(X.F)==C.raw.unmark(U.F)+C.raw.unmark(G0)
assert not C.verify(A,C.enc((((),))),X.c);mut+=1
# Relative prefix carries actual ambient witness back to anchor, despite extra vars.
E0=C.Evidence(A,c=C.cert(C.record(C.ANCHOR)))
K=C.prefixE(E0,C.enc((((3,1),),)))
w=C.mark((1,0,0,1));assert C.Q.val(K.F,w) and C.verify(A,K.F,K.c)
assert C.Q.val(A,C.project(A,K.F,K.c,w))
# Mixed actual RADO absolute negative and anchored relative, then exact prefix.
M=C.caseE(1,[U,E0]);w=C.mark((1,1)+(0,)*(C.width(M.F)-2))
assert C.verify(A,M.F,M.c) and C.Q.val(M.F,w)
assert C.Q.val(A,C.project(A,M.F,M.c,w))
Y=C.prefixE(M,C.enc((((C.width(M.F),1),),)))
wy=C.mark(C.raw.unmark(w)+(1,));assert C.verify(A,Y.F,Y.c) and C.Q.val(Y.F,wy)
assert C.Q.val(A,C.project(A,Y.F,Y.c,wy))
# Independent small original raw affine families: actual complete gate witnesses.
import random
rng=random.Random(2243);random_cases=0;random_negative=0;random_rows=0
for m in (1,2):
 for _ in range(6):
  rows=[]
  for j in range(1+rng.randrange(3)):
   D=[]
   for i in range(rng.randrange(m+1)):
    a=rng.randrange(1<<m)
    if G.rank(D+[a])>len(D):D.append(a)
   rows.append((rng.randrange(1<<m),tuple(D)))
  S=G.defect(rows);Q=C.radoE(m,rows,S)
  assert (Q.c is not None)==(S is not None)
  if S is not None:assert C.verify(A,Q.F,Q.c);random_negative+=1
  c,ok=G.encode(m,rows);assert Q.F==C.mark(c.raw())
  for a in product((0,1),repeat=sum(len(D) for _,D in rows)):
   w=C.mark(c.assignment(a));truth=G.rank(G.literal_vectors(rows,a))==len(rows)
   assert C.Q.val(Q.F,w)==truth;random_rows+=1
  random_cases+=1
print('random actual affine systems',random_cases,'negative receipts',random_negative,'historical raw rows',random_rows)
print('actual Rado negatives',3,'positive witnesses',2,'raw checks',rawchecks,'mutation guards',mut,'largest raw/cert',len(F.F),len(F.c))
print('literal prefix and CASE structural raw/cert',len(X.F),len(X.c),len(Y.F),len(Y.c),'genuine anchor projections',3)
