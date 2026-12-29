"""Nonlinear sparse representatives and shared symbolic rank receipts."""
from pathlib import Path
from itertools import product,combinations
from dataclasses import replace
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2233_C2240/G2236/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2236)')[0],env)
Q,N,Circuit,bits,yes,packet,rank,xor,certificate,verify=map(env.get,('Q','N','Circuit','bits','yes','packet','rank','xor','certificate','verify'))
# Vector polynomial as dict shared-mask -> binary vector, or full map
# dict (shared-mask, private-mask) -> vector. Coefficients are sparse.
def add(P,Q):
 R=dict(P)
 for a,v in Q.items():
  z=R.get(a,0)^v
  if z:R[a]=z
  elif a in R:del R[a]
 return R
def scale(P,L):
 R={}
 for a,v in P.items():
  for b in L:R=add(R,{a|b:v})
 return R
def ev(P,u):
 return xor(v for a,v in P.items() if a&u==a)
def private_coeff(P):
 out={}
 for (a,b),v in P.items():out[b]=add(out.get(b,{}),{a:v})
 return {b:T for b,T in out.items() if T}
def phi(P,u,x):
 return xor(v for (a,b),v in P.items() if a&u==a and b&x==b)
def small_masks(n,d):
 return [sum(1<<i for i in I) for k in range(min(n,d)+1) for I in combinations(range(n),k)]
def span_vecs(P,n,d,u):
 return [phi(P,u,x) for x in small_masks(n,d)]
def all_vecs(P,n,u):return [phi(P,u,x) for x in range(1<<n)]
def defect(sets):
 for k in range(1,len(sets)+1):
  for S in combinations(range(len(sets)),k):
   if rank([v for i in S for v in sets[i]])<k:return S
 return None
def independent(sets):return any(rank(z)==len(sets) for z in product(*sets))
# Exact polynomial-vector common basis receipt.
# coords[(i,private mask)] is sparse list (basis j, coefficient scalar ANF).
def verify_symbolic(Ps,S,U,coords,h,m):
 if not S or tuple(sorted(set(S)))!=tuple(S) or len(U)>=len(S):return False
 if any(i<0 or i>=len(Ps) for i in S):return False
 if any(a<0 or a.bit_length()>h or v<0 or v.bit_length()>m for Uj in U for a,v in Uj.items()):return False
 expected={(i,b):T for i in S for b,T in private_coeff(Ps[i]).items()}
 if set(expected)!=set(coords):return False
 for key,T in expected.items():
  R={}
  for j,L in coords[key]:
   if not 0<=j<len(U) or any(a<0 or a.bit_length()>h for a in L):return False
   R=add(R,scale(U[j],L))
  if R!=T:return False
 return True
def mobius_int(coeff,n,d):
 masks=small_masks(n,d);out={}
 E={S:sum(v for I,v in coeff.items() if I&S==I) for S in masks}
 for S in masks:out[S]=E[S]-sum(v for I,v in out.items() if I&S==I)
 return out,E
def moving(n,positive=False):
 pairs=[(1<<a)|(1<<b) for a,b in combinations(range(n),2)]
 r=len(pairs);m=r+1;k=r+1;U=[{0:1<<j,1<<j:1<<r} for j in range(r)]
 base={(a,S):v for j,S in enumerate(pairs) for a,v in U[j].items()}
 Ps=[dict(base) for _ in range(k)];ns=[n]*k
 if positive:Ps[-1][0,1<<n]=1<<r;ns[-1]=n+1
 coords={(i,S):[(j,frozenset((0,)))] for i in range(k) for j,S in enumerate(pairs)}
 return r,m,Ps,ns,U,coords,pairs
def encode(h,m,Ps,ns,shared=True,mixed=False):
 n=(h if shared else h*len(Ps))+sum(ns);c=Circuit(n+(6 if mixed else 0))
 z=c.gate((),lambda:0);one=c.gate((),lambda:1)
 def addg(a,b):return c.gate((a,b),lambda a,b:a^b)
 def band(a,b):return c.gate((a,b),lambda a,b:a&b)
 def bor(a,b):return c.gate((a,b),lambda a,b:a|b)
 def neg(a):return c.gate((a,),lambda a:1-a)
 def mux(s,a,b):return c.gate((s,a,b),lambda s,a,b:a if s else b)
 def prod(ids):
  t=one
  for i in ids:t=band(t,i)
  return t
 offset=h if shared else h*len(Ps);vecs=[]
 for row,P in enumerate(Ps):
  terms=[]
  for (a,b),v in P.items():
   ids=[(0 if shared else h*row)+j for j in range(h) if a>>j&1]+[offset+j for j in range(ns[row]) if b>>j&1]
   terms.append((prod(ids),v))
  vv=[]
  for j in range(m):
   t=z
   for a,v in terms:
    if v>>j&1:t=addg(t,a)
   vv.append(t)
  vecs.append(vv);offset+=ns[row]
 B=[[z]*m for _ in range(m)];flag=one
 for v in vecs:
  inserted=z
  for j in reversed(range(m)):
   old=B[j];use=band(v[j],old[j]);ins=band(v[j],neg(old[j]));inserted=bor(inserted,ins)
   B[j]=[mux(ins,a,b) for a,b in zip(v,old)]
   v=[band(addg(a,band(use,b)),neg(ins)) for a,b in zip(v,old)]
  flag=band(flag,inserted)
 if not mixed:c.C.append(((flag,1),))
 else:
  def rel(t,*bs):
   a=sum(b<<i for i,b in enumerate(bs[:3]));d=sum(b<<i for i,b in enumerate(bs[3:]))
   return a<5 and d<5 and (a!=d if t or (a<3 and d<3) else a==d and a>=3)
  o=c.gate((flag,)+tuple(range(n,n+6)),rel);c.C.append(((o,1),))
 return c,flag
def prim(h,ns,us,xs,shared):
 return (bits(h,us[0]) if shared else sum((bits(h,u) for u in us),()))+sum((bits(n,x) for n,x in zip(ns,xs)),())
