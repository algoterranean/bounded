"""Actual native checked functional-chain alias preprocessor.
Accept only core A/B then complete consecutive binary gates z=f(x0,x[z-1]).
All other physical raw words get tagged identity; no false alias.
"""
from collections import deque
from itertools import product
def setup(N):
 global CORE
 CORE=tuple(tuple(N.encode_formula([[(0,b),(1,False)]])) for b in (False,True))
def bits(ts):return tuple((t>>k)&1 for t in ts for k in (2,1,0))
def gate(z,t):
 return bits([v for x,y in product(range(2),repeat=2)
     for v in [0,2+x,4,5,2+y]+[4]*z+[5,3-int(t[2*x+y])]+[4]*(z+1)+[5,1]])
def alias(b,tables):
 return CORE[b]+tuple(v for z,t in enumerate(tables,2) for v in gate(z,t))
def decode(F):
 F=tuple(F);b=next((i for i,c in enumerate(CORE) if F[:len(c)]==c),None)
 if b is None:return None
 i=len(CORE[b]);tables=[];z=2
 while i<len(F):
  template=gate(z,(0,0,0,0))
  raw=F[i:i+len(template)]
  if len(raw)!=len(template):return None
  spots=[];p=0
  for x,y in product(range(2),repeat=2):
   p+=5+z+1
   spots.append(3*p+2)
   p+=1+(z+1)+2
  t=tuple(1-raw[k] for k in spots)
  if raw!=gate(z,t):return None
  tables.append(t);i+=len(template);z+=1
 return b,tables
def elapsed(k):return 99+k+sum(34*z+149 for z in range(2,2+k))
def raw_length(k):return 27+sum(24*z+120 for z in range(2,2+k))
def key(F):
 d=decode(F)
 return (0,)+tuple(F) if d is None else (1,)+CORE[d[0]]
def lift(F,a):
 d=decode(F)
 if d is None:return tuple(a)
 w=list(a);assert len(w)==2
 for t in d[1]:w.append(t[2*w[0]+w[-1]])
 return tuple(w)
def project(F,w):return tuple(w if decode(F) is None else w[:2])
# raw head moves independent of output/counter tape; output symbols 1/2 bits;
# counter tape contains 2 symbols in positions 1..z+1, blank sentinel at 0.
START=('start',); HANDOFF=('handoff',)
def act(raw=1,out=None,om=1,c=None,cm=1):return raw,out,om,c,cm
def exp(bs,done):return ('expect',tuple(bs),done) if bs else done
def emit(bs,done):return ('emit',tuple(bs),done) if bs else done
def prefix(r):return bits([0,2+r//2,4,5,2+r%2])
def go_row(b,r):return ('row',b,r)
def after_run(b,r,kind):
 if kind=='prev':return ('sign',b,r,0)
 return exp(bits([1]),go_row(b,r+1) if r<3 else ('inc',b))
def step(s,a,o,c):
 op=s[0]
 bad=('badleft',)
 if op=='start':
  return ('core',()),act(raw=2,om=2,cm=2)
 if op=='core':
  p=s[1]
  if a not in (1,2):return bad,act()
  p=p+(a-1,)
  if p in CORE:return ('init',CORE.index(p),3),act(raw=2)
  if any(k[:len(p)]==p for k in CORE):return ('core',p),act(raw=2)
  return bad,act()
 if op=='init':
  b,n=s[1:]
  if n:return ('init',b,n-1),act(c=2,cm=2)
  return ('rew',go_row(b,0)),act(cm=0)
 if op=='rew':
  done=s[1]
  if c==0:return done,act(cm=2)
  return s,act(cm=0)
 if op=='row':
  b,r=s[1:]
  if r==0 and a==3:return ('success',b),act()
  return exp(prefix(r),('run',b,r,'prev',0)),act()
 if op=='expect':
  bs,done=s[1:]
  if a!=bs[0]+1:return bad,act()
  return exp(bs[1:],done),act(raw=2)
 if op=='run':
  b,r,k,i=s[1:]
  if i<2:
   if a!=(2 if i==0 else 1):return bad,act()
   return ('run',b,r,k,i+1),act(raw=2)
  if a==1 and c==2:return ('run',b,r,k,0),act(raw=2,cm=2)
  if a==2:
   if k=='z' and c==0:return ('rew',after_run(b,r,k)),act(raw=2,cm=0)
   if k=='prev' and c==2:return ('prevlast',b,r),act(raw=2,cm=2)
  return bad,act()
 if op=='prevlast':
  b,r=s[1:]
  if c==0:return ('rew',after_run(b,r,'prev')),act(cm=0)
  return bad,act()
 if op=='sign':
  b,r,i=s[1:]
  if i<2:
   if a!=(1 if i==0 else 2):return bad,act()
   return ('sign',b,r,i+1),act(raw=2)
  if a in (1,2):return ('run',b,r,'z',0),act(raw=2)
  return bad,act()
 if op=='inc':
  b=s[1]
  if c==2:return s,act(cm=2)
  return ('rew',go_row(b,0)),act(c=2)
 if op=='success':
  return emit((1,)+CORE[s[1]],('clear',)),act()
 if op=='emit':
  bs,done=s[1:]
  if o!=0:raise AssertionError("nonblank output")
  return emit(bs[1:],done),act(out=1+bs[0],om=2)
 if op=='badleft':
  if a==0:return ('copy',),act(raw=2,out=1,om=2)
  return s,act(raw=0)
 if op=='copy':
  if a in (1,2):return s,act(raw=2,out=a,om=2)
  return ('clear',),act()
 if op=='clear':
  if c==2:return s,act(cm=2)
  return ('back',),act(om=0)
 if op=='back':
  if o==0:return HANDOFF,act(om=2)
  return s,act(om=0)
 raise AssertionError(s)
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
