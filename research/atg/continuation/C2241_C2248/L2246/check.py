from pathlib import Path
from itertools import product
import random,sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N=Q.N; P=Q.P
def mark(x):return bytes(Q.mark(x))
def bits(m,x):return tuple((x>>i)&1 for i in range(m))
def par(x):return x.bit_count()&1
def system(m,eq):
 B={}
 for a,b in eq:
  while a:
   j=a.bit_length()-1
   if j not in B:B[j]=(a,b);break
   x,y=B[j];a^=x;b^=y
  else:
   if b:return None
 # highest pivot convention, solve from lowest pivot upward
 free=[i for i in range(m) if i not in B]
 def solve(z,hom=False):
  x=sum(((z>>j)&1)<<i for j,i in enumerate(free))
  for p,(a,b) in sorted(B.items()):
   x|=(par(a&x)^(0 if hom else b))<<p
  return x
 w0=solve(0);K=tuple(solve(1<<j,True) for j in range(len(free)))
 return w0,K,len(B)
def samples(m,eq):
 S=system(m,eq)
 if S is None:return (),None
 a,K,r=S
 vals=[]
 for z in range(1<<len(K)):
  w=a
  for j,v in enumerate(K):
   if z>>j&1:w^=v
  vals.append(w)
 assert len(set(vals))==len(vals)
 return tuple(vals),r
def true_clause(c,w):return any((w>>i&1)==b for i,b in c)
def actual_raw(m,C):return mark(N.encode_formula(tuple(C)+tuple(((i,0),(i,1)) for i in range(m))))
def residual(m,eq,C):
 remain=[]
 for c in C:
  false=[(1<<i,1-b) for i,b in c]
  if system(m,eq+false) is not None:remain.append(c)
 return remain
rng=random.Random(2246)
fibers=masschecks=rawchecks=dropchecks=0
for m in range(1,6):
 for _ in range(20):
  target=rng.randrange(1<<m)
  eq=[(a,par(a&target)) for a in (rng.randrange(1<<m) for _ in range(rng.randrange(m+1)))]
  C=[tuple((rng.randrange(m),rng.randrange(2)) for j in range(rng.randrange(1,4))) for i in range(rng.randrange(1,5))]
  F=actual_raw(m,C);V,r=samples(m,eq)
  assert set(V)=={w for w in range(1<<m) if all(par(a&w)==b for a,b in eq)}
  R=residual(m,eq,C)
  for c in C:
   if c not in R:assert all(true_clause(c,w) for w in V);dropchecks+=1
  good=[w for w in V if Q.val(F,mark(bits(m,w)))]
  rawchecks+=len(V);fibers+=1
  for w in good:
   chosen=[next((i,b) for i,b in c if (w>>i&1)==b) for c in R]
   T,t=samples(m,eq+[(1<<i,b) for i,b in chosen]);assert t>=r
   assert len(T)==len(V)//(1<<(t-r)) and all(z in good for z in T)
   masschecks+=1
print('random dynamic syndrome fibers',fibers,'exact clause drops',dropchecks,'residual rank masses',masschecks,'literal raw checks',rawchecks)
# Actual row-dependent parity-CNF with high syndrome rank and huge
# free kernel. No individual literal in the pair clauses is fixed true.
# Optional extra unit clause leaves exactly residual rank one.
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5);ep=N.parse(E,5);u=Q.mark((1,))
parityrows=packets=packedbits=clausechecks=valschecks=0
for h in range(1,5):
 m=2*h
 for b in range(1<<h):
  eq=[((1<<i)|(1<<(h+i)),b>>i&1) for i in range(h)]
  C=[]
  for i in range(h):
   # forbid the two assignments of wrong parity
   C.extend((((i,1-x),(h+i,1-y))) for x,y in product((0,1),repeat=2) if x^y!=(b>>i&1))
  V,r=samples(m,eq);assert r==h and len(V)==1<<h
  assert not residual(m,eq,C)
  for c in C:
   assert all(true_clause(c,w) for w in V)
   assert all(any((w>>i&1)!=s for w in V) for i,s in c)
   clausechecks+=1
  for extra in (False,True):
   C0=C+([((0,1),)] if extra else [])
   F=actual_raw(m,C0);R=residual(m,eq,C0);assert len(R)==int(extra)
   valid=[w for w in V if Q.val(F,mark(bits(m,w)))]
   assert len(valid)==len(V)//(2 if extra else 1);valschecks+=len(V)
   if extra:assert system(m,eq+[(1,1)])[2]-r==1
   # Actual direct first-terminal old Q with genuine separate assignment;
   # syndrome comparison could expose b, not the full assignment.
   a=bits(m,valid[0]); raw=Q.unmark(F)
   M=N.Machine(raw,5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
   hist=[P.snap(M)];M.step();hist.append(P.snap(M))
   z=bytes(Q.packet(P.build(E,raw,hist,1,a)))
   assert Q.qcheck(E,u,F,b'',z,ep)
   assert all(par(mask&valid[0])==rhs for mask,rhs in eq)
   packets+=1;packedbits+=len(z);parityrows+=1
print('actual parity rows',parityrows,'universally true clauses with no fixed literal',clausechecks,'actual reference Val checks',valschecks,'full Q packets',packets,'packed bits',packedbits)
# Structural asymptotic calibration without enumerating huge fibers.
for h in (8,32,128,256):
 m=2*h;eq=[((1<<i)|(1<<(h+i)),i&1) for i in range(h)]
 S=system(m,eq);assert len(S[1])==h and S[2]==h
 for i in range(h):
  C=[((i,1-x),(h+i,1-y)) for x,y in product((0,1),repeat=2) if x^y!=(i&1)]
  assert not residual(m,eq,C)
print('large parity syndrome calibration: original and nullity h; residual 0 at h=8,32,128,256')
