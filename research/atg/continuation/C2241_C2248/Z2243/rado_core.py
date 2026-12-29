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
