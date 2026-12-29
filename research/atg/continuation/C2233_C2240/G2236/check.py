"""Actual affine transversal geometry, rank-deficiency receipt, raw/Q controls."""
from pathlib import Path
from itertools import product,combinations
from dataclasses import replace
import random,sys
C=Path(__file__).resolve().parents[2]
p=C/'C2209_C2216/G2212/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2212)')[0],env)
Q,N,Circuit,bits,yes,packet=map(env.get,('Q','N','Circuit','bits','yes','packet'))
def xor(xs):
 z=0
 for x in xs:z^=x
 return z
# Binary affine set specified by one base and independent direction vectors.
def values(A):
 b,G=A
 return [b^xor(g for i,g in enumerate(G) if t>>i&1) for t in range(1<<len(G))]
def reps(A):return [A[0]]+[A[0]^g for g in A[1]]
def rank(vs):
 B={}
 for v in vs:
  while v:
   j=v.bit_length()-1
   if j in B:v^=B[j]
   else:B[j]=v;break
 return len(B)
def span_gens(sets,S):return [z for i in S for z in (sets[i][0],*sets[i][1])]
def defect(sets):
 # Small diagnostic only. For certificate acceptance subset is supplied.
 for k in range(1,len(sets)+1):
  for S in combinations(range(len(sets)),k):
   if rank(span_gens(sets,S))<k:return S
 return None
def certificate(sets,S):
 if S is None:return None
 U=[];B={}
 for x in span_gens(sets,S):
  y=x
  while y and y.bit_length()-1 in B:y^=B[y.bit_length()-1][0]
  if y:
   # store a triangular basis of its *actual* vectors (reduced is fine)
   B[y.bit_length()-1]=(y,1<<len(U));U.append(y)
 coeffs=[]
 for x in span_gens(sets,S):
  y=x;mask=0
  while y:
   z,c=B[y.bit_length()-1];y^=z;mask^=c
  coeffs.append(mask)
 return tuple(S),tuple(U),tuple(coeffs)
def verify(sets,cert,m):
 if cert is None:return False
 S,U,coeffs=cert
 if not S or tuple(sorted(set(S)))!=S or any(i<0 or i>=len(sets) for i in S) or len(U)>=len(S):return False
 if any(u<0 or u.bit_length()>m for u in U):return False
 gs=span_gens(sets,S)
 return len(gs)==len(coeffs) and all(0<=t<(1<<len(U)) and xor(u for j,u in enumerate(U) if t>>j&1)==g for g,t in zip(gs,coeffs))
def family(k,positive):
 # First k families lie in U of dimension k-1 except positive last
 # adds one outside generator. Extra row spans independent outside e_k.
 m=k+1;U=tuple(1<<i for i in range(k-1))
 A=[(1<<i,tuple(g for g in U if g!=1<<i)) for i in range(k-1)]
 A.append((0,U+((1<<(k-1),) if positive else ())))
 A.append((1<<k,()))
 return m,A
def exists(sets,use_reps=False):
 fn=reps if use_reps else values
 return any(rank(x)==len(sets) for x in product(*(fn(A) for A in sets)))
rng=random.Random(2236);tests=neg=0
for m in range(1,5):
 for _ in range(60):
  n=rng.randrange(1,5);sets=[]
  for j in range(n):
   G=[]
   for _ in range(rng.randrange(m+1)):
    g=rng.randrange(1<<m)
    if rank(G+[g])>len(G):G.append(g)
   sets.append((rng.randrange(1<<m),tuple(G)))
  S=defect(sets);c=certificate(sets,S);t=exists(sets)
  assert t==exists(sets,True) and t==(S is None)
  if S is not None:assert verify(sets,c,m);neg+=1
  tests+=1
print('random affine transversal systems',tests,'negative',neg,flush=True)
for k in (3,4,8,16,32,48,96):
 m,A=family(k,False);S=tuple(range(k));c=certificate(A,S)
 assert verify(A,c,m) and len(c[1])==k-1
 # Every strict subset of first k has rank >= its size: one positive-base
 # hyperplane spans U unless subset solely last, which also spans U.
 assert all(rank(span_gens(A,[i]))==k-1 for i in range(k))
 P=family(k,True)[1]
 # Explicit independent representatives all belong to actual affine sets.
 w=tuple(1<<i for i in range(k+1))
 assert all(w[i] in reps(P[i]) for i in range(k+1)) and rank(w)==k+1
 print('Hall-Rado family',k,'ambient',m,'rows',len(A),'deficient subset',len(S),'rank',len(c[1]),'min choice exponent',k-2,flush=True)
def encode(m,sets,mixed=False):
 widths=[len(G) for _,G in sets];n=sum(widths);c=Circuit(n+(6 if mixed else 0));offset=0
 zero=c.gate((),lambda:0);one=c.gate((),lambda:1)
 def gxor(a,b):return c.gate((a,b),lambda a,b:a^b)
 def band(a,b):return c.gate((a,b),lambda a,b:a&b)
 def bor(a,b):return c.gate((a,b),lambda a,b:a|b)
 def neg(a):return c.gate((a,),lambda a:1-a)
 def mux(s,a,b):return c.gate((s,a,b),lambda s,a,b:a if s else b)
 vectors=[]
 for b,G in sets:
  row=[]
  for j in range(m):
   z=one if b>>j&1 else zero
   for i,g in enumerate(G):
    if g>>j&1:z=gxor(z,offset+i)
   row.append(z)
  vectors.append(row);offset+=len(G)
 B=[[zero]*m for _ in range(m)];all_good=one
 for v in vectors:
  inserted=zero
  for j in reversed(range(m)):
   old=B[j]
   use=band(v[j],old[j]);insert=band(v[j],neg(old[j]))
   inserted=bor(inserted,insert)
   B[j]=[mux(insert,a,b) for a,b in zip(v,old)]
   v=[band(gxor(a,band(use,b)),neg(insert)) for a,b in zip(v,old)]
  all_good=band(all_good,inserted)
 if not mixed:c.C.append(((all_good,1),))
 else:
  def rel(t,*bs):
   a=sum(b<<i for i,b in enumerate(bs[:3]));d=sum(b<<i for i,b in enumerate(bs[3:]))
   return a<5 and d<5 and (a!=d if t or (a<3 and d<3) else a==d and a>=3)
  o=c.gate((all_good,)+tuple(range(n,n+6)),rel);c.C.append(((o,1),))
 return c,all_good
def literal_vectors(sets,alpha):
 out=[];j=0
 for b,G in sets:
  out.append(b^xor(g for i,g in enumerate(G) if alpha[j+i]))
  j+=len(G)
 return out
E,parsed=yes();rc=0;full=0;reuse=0;mc=0;maxraw=0
for positive in (False,True):
 m,A=family(3,positive);n=sum(len(G) for b,G in A)
 for mixed in (False,True):
  c,ok=encode(m,A,mixed);F=c.raw();maxraw=max(maxraw,len(F));r=None
  alphas=list(product((0,1),repeat=n))
  # Test all primary assignments for rank; mixed actual raw sample includes
  # genuinely dependent and (on positive family) independent assignments.
  for alpha in alphas:
   good=rank(literal_vectors(A,alpha))==len(A)
   if mixed and alpha not in alphas[:2]+alphas[-2:] and not good:continue
   cnt=0
   for k in range(8 if mixed else 1):
    w=c.assignment(alpha+(bits(3,k)+bits(3,0) if mixed else ()))
    assert w[ok]==good
    valid=N.raw_verify(F,w)
    assert valid==(k in ((1,2,3,4) if good else (1,2)) if mixed else good)
    if mixed:mc+=1
    else:rc+=1
    if valid:
     cnt+=1
     if r is None:r=packet(E,parsed,F,w);full+=1
     else:
      rr=replace(r,assignment=Q.mark(w));assert rr.trace is r.trace and rr.clock is r.clock and N.raw_verify(F,Q.unmark(rr.assignment));reuse+=1
   if mixed:assert cnt==2+2*good
  print('actual rank/transversal',positive,'mixed',mixed,'gates',len(c.g),'raw bits',len(F),flush=True)
print('actual raw rank checks',rc,'mixed checks',mc,'full Q',full,'same-record substitutions',reuse,'max raw bits',maxraw,flush=True)
# Concrete globally sound raw prefix receipt for generated deficient block.
m,A=family(3,False);c=certificate(A,(0,1,2));B=encode(m,A)[0].raw()
def prefix(F,cert):return tuple(F[:len(B)])==B and verify(A,cert,m)
n=0
for clause in (((0,1),),((200,1),),()):
 F=B+N.encode_formula((clause,))
 assert prefix(F,c) and not prefix(F[3:],c)
 S,U,V=c
 assert not prefix(F,(S,U,V[:-1])) and not prefix(F,(S,U,(V[0]^1,)+V[1:]))
 n+=4
print('actual prefix receipt guards',n,flush=True)
