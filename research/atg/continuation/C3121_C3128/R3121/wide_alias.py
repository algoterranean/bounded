"""Native width-declared arbitrary CNF core, count header, proof-bearing chain.
Retained core: natural-width tautological declaration + any CNF at that width.
Physical count of body clauses via taut H0 repeated, H1 terminator.
Initial proof mode UNKNOWN; R3113 local proof protocol then arbitrary depth.
"""
from pathlib import Path
from itertools import product
from collections import deque
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3113_C3120/R3113'))
import proof_chain as P
C=P.C;bits=C.bits
START=('g_start',);HANDOFF=C.HANDOFF
def setup(N0):
 global N
 N=N0;P.setup(N)
def decl(m):
 assert m>=2
 return tuple(N.encode_formula([[(m-1,True),(m-1,False)]]))
def keycore(m,body):return decl(m)+tuple(N.encode_formula(body))
def alias(m,body,tables,claims):
 assert len(tables)==len(claims)
 return decl(m)+P.H[0]*len(body)+P.H[1]+tuple(N.encode_formula(body))+tuple(v for z,(t,c) in enumerate(zip(tables,claims),m) for v in (*P.H[c],*C.gate(z,t),*(P.unit(z,c) if c!=P.NONE else ())))
def tokens(F):
 if len(F)%3:return None
 return [4*F[i]+2*F[i+1]+F[i+2] for i in range(0,len(F),3)]
def decode(F):
 F=tuple(F);ts=tokens(F)
 if ts is None or ts[:2]!=[0,2]:return None
 j=2
 while j<len(ts) and ts[j]==4:j+=1
 m=j-2
 if m<2 or F[:len(decl(m))]!=decl(m):return None
 i=len(decl(m));count=0
 while F[i:i+len(P.H[0])]==P.H[0]:i+=len(P.H[0]);count+=1
 if F[i:i+len(P.H[1])]!=P.H[1]:return None
 i+=len(P.H[1]);begin=i
 for _ in range(count):
  if F[i:i+3]!=bits([0]):return None
  i+=3
  while F[i:i+3]!=bits([1]):
   if F[i:i+3] not in (bits([2]),bits([3])):return None
   i+=3;n=0
   while F[i:i+3]==bits([4]):n+=1;i+=3
   if not 1<=n<=m or F[i:i+3]!=bits([5]):return None
   i+=3
  i+=3
 core=decl(m)+F[begin:i];z=m;know=P.UNKNOWN;tables=[];claims=[]
 while i<len(F):
  c=next((j for j,h in enumerate(P.H) if F[i:i+len(h)]==h),None)
  if c is None:return None
  i+=len(P.H[c]);n=len(C.gate(z,(0,)*4));raw=F[i:i+n];i+=n
  if len(raw)!=n:return None
  spots=[];p=0
  for x,y in product(range(2),repeat=2):
   p+=5+z+1;spots.append(3*p+2);p+=1+(z+1)+2
  t=tuple(1-raw[k] for k in spots)
  if raw!=C.gate(z,t) or not P.checktable(0,know,c,t):return None
  if c!=P.NONE:
   u=P.unit(z,c)
   if F[i:i+len(u)]!=u:return None
   i+=len(u)
  tables.append(t);claims.append(c);know=P.UNKNOWN if c==P.NONE else c;z+=1
 return m,core,tables,claims,count
def key(F):
 d=decode(F);return (0,)+tuple(F) if d is None else (1,)+d[1]
def lift(F,a):
 d=decode(F)
 if d is None:return tuple(a)
 w=list(a);assert len(w)==d[0]
 for t in d[2]:w.append(t[2*w[0]+w[-1]])
 return tuple(w)
def project(F,w):
 d=decode(F);return tuple(w if d is None else w[:d[0]])
# Generic state helpers. Output copy is done only on consumed raw bits.
def act(raw=1,out=None,om=1,c=None,cm=1,k=None,km=1):
 return raw,out,om,c,cm,k,km
def expect(bs,done,cp=True):return ('g_expect',tuple(bs),done,cp) if bs else done
def rewind(done):return ('g_rew',done)
def readrun(kind,done,n=0,i=0):return ('g_run',kind,done,n,i)
def bad():return ('g_erase',)
def step(s,a,o,c,k):
 op=s[0]
 if op=='g_start':
  return ('g_tag',),act(raw=2,om=2,cm=2,km=2)
 if op=='g_tag':
  return expect(bits([0,2]),readrun('new',None)),act(out=2,om=2)
 if op=='g_expect':
  bs,done,cp=s[1:]
  if a!=bs[0]+1:return bad(),act()
  return expect(bs[1:],done,cp),act(raw=2,out=a if cp else None,om=2 if cp else 1)
 if op=='g_run':
  mode,done,n,i=s[1:]
  if i<2:
   if a!=(2 if i==0 else 1):return bad(),act()
   return readrun(mode,done,n,i+1),act(raw=2,out=a,om=2)
  if a==1:
   if mode!='new' and c!=2:return bad(),act()
   if mode=='new' and c!=0:return bad(),act()
   return readrun(mode,done,min(2,n+1)),act(raw=2,out=a,om=2,c=2 if mode=='new' else None,cm=2)
  if a!=2:return bad(),act()
  if mode=='new':
   if n<2 or c!=0:return bad(),act()
   # Add one sentinel extra counter symbol: expect z=m output name m+1.
   nxt=expect(bits([3]),readrun('prev',expect(bits([1]),('g_count',()))))
   return rewind(nxt),act(raw=2,out=a,om=2,c=2)
  if n==0 or c!=2:return bad(),act()
  if mode=='prev':return ('g_prevlast',done),act(raw=2,out=a,om=2,cm=2)
  return rewind(done),act(raw=2,out=a,om=2,cm=0)
 if op=='g_prevlast':
  if c!=0:return bad(),act()
  return rewind(s[1]),act(cm=0)
 if op=='g_rew':
  if c==0:return s[1],act(cm=2)
  return s,act(cm=0)
 if op=='g_count':
  p=s[1]
  if a not in (1,2):return bad(),act()
  p=p+(a-1,)
  if p==P.H[0]:return ('g_count',()),act(raw=2,k=2,km=2)
  if p==P.H[1]:return ('g_body',),act(raw=2,km=0)
  if any(h[:len(p)]==p for h in P.H[:2]):return ('g_count',p),act(raw=2)
  return bad(),act()
 if op=='g_body':
  if k==0:return P.header(0,P.UNKNOWN),act()
  return expect(bits([0]),('g_lit',())),act()
 if op=='g_lit':
  p=s[1]
  if a not in (1,2):return bad(),act()
  p=p+(a-1,)
  if len(p)<3:return ('g_lit',p),act(raw=2,out=a,om=2)
  if p==bits([1]):return ('g_body',),act(raw=2,out=a,om=2,k=0,km=0)
  if p in (bits([2]),bits([3])):return readrun('lt',('g_lit',())),act(raw=2,out=a,om=2)
  return bad(),act()
 if op=='g_erase':
  return ('g_erasing',),act(om=0)
 if op=='g_erasing':
  if o==0:return ('g_badleft',),act(om=2)
  return s,act(out=0,om=0)
 if op=='g_badleft':
  if a==0:return ('g_copy',),act(raw=2,out=1,om=2)
  return s,act(raw=0)
 if op=='g_copy':
  if a in (1,2):return s,act(raw=2,out=a,om=2)
  return ('g_clear_k',),act()
 if op=='g_clear_k':
  if k!=0:return s,act(km=2)
  return ('clear',),act()
 # Accepted proof-chain suffix: existing checked transitions, only no new
 # core emission (already written), and malformed fallback erases old output.
 if op=='success':return ('g_clear_k',),act()
 t,(rm,ow,om,cw,cm)=P.step(s,a,o,c)
 return (bad() if t==('badleft',) else t),act(rm,ow,om,cw,cm)
def states():
 ss=[START];idx={START:0};todo=deque(ss)
 while todo:
  s=todo.popleft()
  for a,o,c,k in product(range(4),range(3),(0,2),(0,2)):
   try:t,_=step(s,a,o,c,k)
   except AssertionError:continue
   if t!=HANDOFF and t not in idx:idx[t]=len(ss);ss.append(t);todo.append(t)
 return ss,idx
def put_native(N,rows,q,ss,idx,handoff):
 for s in ss:
  for a,o,c,k in product(range(4),range(3),(0,2),(0,2)):
   try:t,(rm,ow,om,cw,cm,kw,km)=step(s,a,o,c,k)
   except AssertionError:continue
   dest=handoff if t==HANDOFF else idx[t]
   rows[N.scan_index(idx[s],a,(o,c,k,0,0))]=N.Row(dest,(o if ow is None else ow,c if cw is None else cw,k if kw is None else kw,0,0,rm,om,cm,km,1,1))
