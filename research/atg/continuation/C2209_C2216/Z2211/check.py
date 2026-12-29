from closure import *
from itertools import product
from collections import Counter
import random
rng=random.Random(2211)

def brute(F):
 n=width(F)
 if n>4:return None # diagnostic unenumerated leaf
 for a in product((0,1),repeat=n):
  w=mark(a)
  if Q.val(F,w):return w
 return None

def ambient(node):
 # Finite test oracle only; unavailable in real omitted hull.
 if node.tag in (ANCHOR,RAW):return brute(node.F)
 if node.tag==FALSE:return None
 if node.tag in (AND,OR):
  u,v=node.args;a,b=ambient(u),ambient(v)
  if node.tag==AND:return None if a is None or b is None else mark(raw.unmark(a)+raw.unmark(b)+(0,))
  if a is not None:return mark((0,)+raw.unmark(a)+(0,)*width(v.F))
  if b is not None:return mark((1,)+(0,)*width(u.F)+raw.unmark(b))
  return None
 u=node.args[0];w=ambient(u)
 if w is None:return None
 if node.tag==J:return mark((0,)+raw.unmark(w))
 if node.tag==PIN:return w if Q.val(node.F,w) else None
 if node.tag in (AFF_G,AFF_J):
  lift=A.lift(u.F,node.payload,w)
  return lift if node.tag==AFF_J else mark(raw.unmark(lift)[1:])
 raise ValueError(node.tag)

def validate(anchor,E):
 if E.w is not None:
  assert Q.val(E.F,E.w) and E.c is None
  return (1,0,0)
 if E.c is not None:
  node=parse_tree(anchor,E.F,E.c);assert node is not None
  # Explicit uniform data bound, much looser than observed.
  assert len(E.c)<=(len(E.F)+2)**6
  w=ambient(node)
  if w is not None:assert Q.val(E.F,w) and Q.val(anchor,project(anchor,E.F,E.c,w))
  return (0,1,int(w is not None))
 return (0,0,0)

A0=enc((((0,1),),))
N=Evidence(A0,c=cert(record(ANCHOR)))
P=Evidence(enc((((0,1),(1,1)),)),w=mark((1,0)))
Z=Evidence(enc(((),)),c=cert(record(FALSE)))
U=Evidence(enc((((0,0),),)))
# Basic evidence truth tables, including dominated unknown children.
for t in [andE(N,U),andE(U,N),andE(N,P),andE(P,P),orE(N,Z),orE(Z,N),orE(P,U),orE(U,P),jE(N),jE(P),pinE(N,((0,1),)),pinE(P,((1,0),)),affE(N,(1,),(0,),2,first_left=True)]:
 validate(A0,t)
assert andE(U,P).w is None and orE(U,Z).c is None and pinE(P,((0,0),)).w is None
counts=[0,0,0];bad=0;maxlen=maxcert=0
for _ in range(95):
 E=rng.choice([N,P,Z,U])
 for k in range(rng.randrange(1,6)):
  op=rng.randrange(6)
  V=rng.choice([N,P,Z,U])
  if op==0:E=andE(E,V)
  elif op==1:E=orE(E,V)
  elif op==2:E=jE(E)
  elif op==3 and width(E.F)>0:E=pinE(E,((rng.randrange(width(E.F)),rng.randrange(2)),))
  elif op in (4,5) and width(E.F)<=10:
   m=width(E.F);n=max(1,m+1);s=tuple(rng.randrange(2) for _ in range(m));L=tuple((1<<i)|(s[i]<<m) for i in range(m))
   E=affE(E,L,s,n,first_left=op==5)
  a=validate(A0,E);counts=[x+y for x,y in zip(counts,a)]
  if E.c is not None:
   maxlen=max(maxlen,len(E.F));maxcert=max(maxcert,len(E.c))
   assert not verify(A0,E.F,E.c[:-1]);bad+=1
   assert not verify(A0,E.F,append_cert(E.c,RAW,enc(())));bad+=1
   assert not verify(A0,enc(parsed(E.F)+(((0,0),),)),E.c);bad+=1
print('actual compositional receipt tasks: positive,negative,ambient-positive negative',counts,'malformed rejects',bad,'max raw bits',maxlen,'max cert bits',maxcert)
# Arbitrarily deep actual unary wrappers, no degree growth from term depth.
E=N
for _ in range(24):E=jE(E)
assert verify(A0,E.F,E.c) and len(E.c)<(len(E.F)+2)**6
node=parse_tree(A0,E.F,E.c);w=ambient(node);assert Q.val(E.F,w) and Q.val(A0,project(A0,E.F,E.c,w))
print('actual 24-deep J certificate',len(E.F),'raw bits',len(E.c),'receipt bits')
# Concrete public nonlinear task sampler on adaptive low-leak records:
# sample a dense positive raw clause. The next composed negative task
# depends on emitted bits/offset, not hidden anchor witness.
# Two masked offset paths: one public coin; branch0 independent mask,
# branch1 exposes the first witness bit. Defect≤1 on both branches.
A0=enc((((0,1),(1,1)),));wm=mark((1,0));m=2
passes=0;traces=0;mass=Counter();neg=0
for wsecret in (1,2,3):
 for r in range(1<<3):
  branch=r&1;s0=(wsecret&1) if branch else ((wsecret&1)^((r>>1)&1));s1=((wsecret>>1)&1)^((r>>2)&1)
  L=(1|(s0<<2),2|(s1<<2));s=(s0,s1)
  E0=Evidence(A0,c=cert(record(ANCHOR)))
  E=affE(E0,L,s,3,first_left=True)
  assert verify(A0,E.F,E.c)
  # Public selector determines the dense positive constraint, and a
  # candidate from two fresh bits is accepted with exactly 3/4 probability.
  G=enc((((0,s0),(1,s1)),))
  for u in product((0,1),repeat=2):
   traces+=1;good=Q.val(G,mark(u))
   if not good:continue
   Pos=Evidence(G,w=mark(u));Pos2=andE(jE(Pos),Pos)
   assert Q.val(Pos2.F,Pos2.w)
   # Actual nonlinear next term depends on the sampled public witness bit.
   Next=andE(E,Pos2) if u[0]^u[1] else orE(E,jE(Z))
   assert verify(A0,Next.F,Next.c)
   neg+=1;passes+=1;mass[wsecret]+=1
assert all(v==24 for v in mass.values())
print('adaptive public sampled closure traces',traces,'joint good actual positive+negative receipt tasks',neg,'uniform per secret legal mass',next(iter(mass.values()))/32,'bit leakage at most 1')
