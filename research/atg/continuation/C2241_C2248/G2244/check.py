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
rng=random.Random(2244);sys=neg=0;coeffchecks=0;intchecks=0
for n in range(1,7):
 for _ in range(20):
  cs={m:rng.randrange(-10,11) for m in small_masks(n,2)}
  recovered,E=mobius_int(cs,n,2);assert recovered==cs
  intchecks+=len(cs)
for _ in range(100):
 m=rng.randrange(1,5);k=rng.randrange(1,5);ns=[rng.randrange(1,4) for i in range(k)]
 Ps=[{(0,b):v for b in small_masks(n,2) if (v:=rng.randrange(1<<m))} for n in ns]
 sparse=[span_vecs(P,n,2,0) for P,n in zip(Ps,ns)]
 full=[all_vecs(P,n,0) for P,n in zip(Ps,ns)]
 for P,n,A,B in zip(Ps,ns,sparse,full):
  # Recover each coefficient by actual Boolean subset sum (Möbius over F2).
  for S in small_masks(n,2):
   z=xor(phi(P,0,T) for T in small_masks(n,2) if T&S==T)
   assert z==P.get((0,S),0);coeffchecks+=1
  assert rank(A)==rank(B)==rank(P.values())
 assert independent(sparse)==independent(full)==(defect(sparse) is None)
 if defect(sparse) is not None:neg+=1
 sys+=1
print('nonlinear choice systems',sys,'negative',neg,'coeff recovery',coeffchecks,'integer Moebius checks',intchecks,flush=True)
# Moving subspace family: r=binom(n,2), h=r. Shared u controls EVERY
# choice through same moving basis U_j=e_j+u_j e_out.
def moving(n,positive=False):
 pairs=[(1<<a)|(1<<b) for a,b in combinations(range(n),2)]
 r=len(pairs);m=r+1;k=r+1;U=[{0:1<<j,1<<j:1<<r} for j in range(r)]
 base={(a,S):v for j,S in enumerate(pairs) for a,v in U[j].items()}
 Ps=[dict(base) for _ in range(k)];ns=[n]*k
 if positive:Ps[-1][0,1<<n]=1<<r;ns[-1]=n+1
 coords={(i,S):[(j,frozenset((0,)))] for i in range(k) for j,S in enumerate(pairs)}
 return r,m,Ps,ns,U,coords,pairs
for n in (3,4,6,8,12):
 h,m,Ps,ns,U,coords,pairs=moving(n)
 assert verify_symbolic(Ps,tuple(range(len(Ps))),U,coords,h,m)
 # each marginal union spans whole ambient, independent private/shared choices possible
 basis=[phi(Ps[j],0,pairs[j]) for j in range(h)]
 basis.append(phi(Ps[-1],1,pairs[0]))
 assert rank(basis)==m
 for _ in range(12):
  u=rng.randrange(1<<h);z=[phi(P,u,rng.randrange(1<<n)) for P in Ps]
  assert rank(z)<len(Ps)
 bad=coords.copy();bad[0,pairs[0]]=[(0,frozenset((0,1)))]
 assert not verify_symbolic(Ps,tuple(range(len(Ps))),U,bad,h,m)
 print('moving subspace n',n,'shared h',h,'families',len(Ps),'basis size',len(U),'symbolic identities',len(coords),'independent marginals rank',rank(basis),flush=True)
# Also nonconstant coefficient multiplier identity: (1+u0)*U0.
U=[{0:1,1:2}];P=scale(U[0],{0,1})
Ps=[{(a,1):v for a,v in P.items()}]*2
coords={(i,1):[(0,frozenset((0,1)))] for i in range(2)}
assert verify_symbolic(Ps,(0,1),U,coords,1,2)
print('nonconstant shared multiplier identity PASS',flush=True)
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
E,parsed=yes();rawcnt=0;full=0;reuse=0;maxraw=0
for positive,shared,mixed in ((False,True,False),(False,False,False),(True,True,False),(False,True,True),(True,True,True)):
 h,m,Ps,ns,U,coords,pairs=moving(3,positive);k=len(Ps)
 c,flag=encode(h,m,Ps,ns,shared,mixed);F=c.raw();maxraw=max(maxraw,len(F));rec=None
 cases=[([0]*k,[0]*k),([0]*k,list(pairs)+[1<<3 if positive else pairs[0]]),([0]*(k-1)+[1],list(pairs)+[pairs[0]])]
 cases += [([u]*k,[rng.randrange(1<<n) for n in ns]) for u in (1,3)]
 for us,xs in cases:
  if shared:us=[us[0]]*k
  good=rank([phi(P,u,x) for P,u,x in zip(Ps,us,xs)])==k;cnt=0
  for x in range(8 if mixed else 1):
   a=c.assignment(prim(h,ns,us,xs,shared)+(bits(3,x)+bits(3,0) if mixed else ()))
   assert a[flag]==good
   hit=N.raw_verify(F,a);assert hit==(x in ((1,2,3,4) if good else (1,2)) if mixed else good);rawcnt+=1
   if hit:
    cnt+=1
    if rec is None:rec=packet(E,parsed,F,a);full+=1
    else:
     rr=replace(rec,assignment=Q.mark(a));assert rr.trace is rec.trace and rr.clock is rec.clock and N.raw_verify(F,Q.unmark(rr.assignment));reuse+=1
  if mixed:assert cnt==2+2*good
 print('actual raw shared',shared,'positive',positive,'mixed',mixed,'raw bits',len(F),flush=True)
print('actual raw rank/mixed checks',rawcnt,'full Q',full,'same-record substitutions',reuse,'max raw bits',maxraw,flush=True)
