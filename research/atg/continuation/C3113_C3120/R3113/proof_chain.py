"""Actual native local proof protocol for literal gate chain with unit obligations.
Each gate carries a raw tautological header encoding claim none/0/1; check the
local truth-table implication from the prior proven unit (or initial core).
"""
from collections import deque
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3105_C3112/R3105'))
import chain_alias as C
START=C.START;HANDOFF=C.HANDOFF;act=C.act;exp=C.exp;emit=C.emit;bits=C.bits
UNKNOWN=3;INITIAL=2;NONE=2
def setup(N):
 C.setup(N)
 global H
 H=tuple(tuple(N.encode_formula([row])) for row in (
  [(0,True),(0,False)],[(0,False),(0,True)],[(0,True),(0,False),(0,True)]))
def unit(z,b):return bits([0,3-b]+[4]*(z+1)+[5,1])
def allowed(b,know,x,y):
 return (x==b or y==0) if know==INITIAL else (True if know==UNKNOWN else y==know)
def checktable(b,know,claim,t):
 return claim==NONE or all(not allowed(b,know,x,y) or t[2*x+y]==claim for x,y in product(range(2),repeat=2))
def alias(b,tables,claims):
 assert len(tables)==len(claims)
 return C.CORE[b]+tuple(v for z,(t,c) in enumerate(zip(tables,claims),2) for v in (*H[c],*C.gate(z,t),*(unit(z,c) if c!=NONE else ())))
def decode(F):
 F=tuple(F);b=next((i for i,c in enumerate(C.CORE) if F[:len(c)]==c),None)
 if b is None:return None
 i=len(C.CORE[b]);tables=[];claims=[];z=2;know=INITIAL
 while i<len(F):
  c=next((j for j,h in enumerate(H) if F[i:i+len(h)]==h),None)
  if c is None:return None
  i+=len(H[c]);n=len(C.gate(z,(0,)*4));raw=F[i:i+n];i+=n
  if len(raw)!=n:return None
  spots=[];p=0
  for x,y in product(range(2),repeat=2):
   p+=5+z+1;spots.append(3*p+2);p+=1+(z+1)+2
  t=tuple(1-raw[k] for k in spots)
  if raw!=C.gate(z,t) or not checktable(b,know,c,t):return None
  if c!=NONE:
   u=unit(z,c)
   if F[i:i+len(u)]!=u:return None
   i+=len(u)
  tables.append(t);claims.append(c);know=UNKNOWN if c==NONE else c;z+=1
 return b,tables,claims
def key(F):
 d=decode(F);return (0,)+tuple(F) if d is None else (1,)+C.CORE[d[0]]
def lift(F,a):
 d=decode(F)
 if d is None:return tuple(a)
 w=list(a);assert len(w)==2
 for t in d[1]:w.append(t[2*w[0]+w[-1]])
 return tuple(w)
def project(F,w):return tuple(w if decode(F) is None else w[:2])
def elapsed(claims):
 return C.elapsed(len(claims))+sum(len(H[c])+(4*z+17 if c!=NONE else 0) for z,c in enumerate(claims,2))
def raw_length(claims):
 return C.raw_length(len(claims))+sum(len(H[c])+(3*z+15 if c!=NONE else 0) for z,c in enumerate(claims,2))
def header(b,know):return ('header',b,know,())
def row(ctx,r):return ('row',ctx,r)
def finish(ctx):
 b,know,claim=ctx
 return ('inc',b,UNKNOWN if claim==NONE else claim)
def after_run(ctx,r,k):
 if k=='prev':return ('sign',ctx,r,0)
 if k=='unit':return exp(bits([1]),finish(ctx))
 done=row(ctx,r+1) if r<3 else (finish(ctx) if ctx[2]==NONE else exp(bits([0,3-ctx[2]]),('run',ctx,0,'unit',0)))
 return exp(bits([1]),done)
def step(s,a,o,c):
 op=s[0];bad=('badleft',)
 if op=='init':
  b,n=s[1:]
  if n:return ('init',b,n-1),act(c=2,cm=2)
  return ('rew',header(b,INITIAL)),act(cm=0)
 if op=='header':
  b,know,p=s[1:]
  if not p and a==3:return ('success',b),act()
  if a not in (1,2):return bad,act()
  p=p+(a-1,)
  if p in H:return row((b,know,H.index(p)),0),act(raw=2)
  if any(h[:len(p)]==p for h in H):return ('header',b,know,p),act(raw=2)
  return bad,act()
 if op=='row':
  ctx,r=s[1:];return exp(C.prefix(r),('run',ctx,r,'prev',0)),act()
 if op=='run':
  ctx,r,k,i=s[1:]
  if i<2:
   if a!=(2 if i==0 else 1):return bad,act()
   return ('run',ctx,r,k,i+1),act(raw=2)
  if a==1 and c==2:return ('run',ctx,r,k,0),act(raw=2,cm=2)
  if a==2:
   if k!='prev' and c==0:return ('rew',after_run(ctx,r,k)),act(raw=2,cm=0)
   if k=='prev' and c==2:return ('prevlast',ctx,r),act(raw=2,cm=2)
  return bad,act()
 if op=='prevlast':
  ctx,r=s[1:]
  if c==0:return ('rew',after_run(ctx,r,'prev')),act(cm=0)
  return bad,act()
 if op=='sign':
  ctx,r,i=s[1:]
  if i<2:
   if a!=(1 if i==0 else 2):return bad,act()
   return ('sign',ctx,r,i+1),act(raw=2)
  if a in (1,2):
   b,know,claim=ctx
   if claim!=NONE and allowed(b,know,r//2,r%2) and 2-a!=claim:return bad,act()
   return ('run',ctx,r,'z',0),act(raw=2)
  return bad,act()
 if op=='inc':
  b,know=s[1:]
  if c==2:return s,act(cm=2)
  return ('rew',header(b,know)),act(c=2)
 return C.step(s,a,o,c)
def states():
 ss=[START];idx={START:0};todo=deque(ss)
 while todo:
  s=todo.popleft()
  for a,o,c in product(range(4),range(3),(0,2)):
   try:t,_=step(s,a,o,c)
   except AssertionError:continue
   if t!=HANDOFF and t not in idx:idx[t]=len(ss);ss.append(t);todo.append(t)
 return ss,idx
def put_native(N,rows,q,ss,idx,handoff):
 for s in ss:
  for a,o,c in product(range(4),range(3),(0,2)):
   try:t,(rm,ow,om,cw,cm)=step(s,a,o,c)
   except AssertionError:continue
   dest=handoff if t==HANDOFF else idx[t]
   rows[N.scan_index(idx[s],a,(o,c,0,0,0))]=N.Row(dest,(o if ow is None else ow,c if cw is None else cw,0,0,0,rm,om,cm,1,1,1))
