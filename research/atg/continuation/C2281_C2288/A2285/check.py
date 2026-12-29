from pathlib import Path
from dataclasses import dataclass
import sys
sys.path.insert(0,str((Path(__file__).resolve().parents[2]/'C2009_C2016/G2012').resolve()))
from outer import *
class Trie:
 def __init__(self,fixed=0):self.nodes=[{}];self.accept=set();self.fixed=fixed;self.cached=None
 def endpoint(self,F):
  v=0
  for b in unmark(F):
   if b not in self.nodes[v]:self.nodes[v][b]=len(self.nodes);self.nodes.append({})
   v=self.nodes[v][b]
  if self.fixed and len(self.nodes)>self.fixed:raise ValueError('fixed capacity')
  return v
 def set(self,F,yes):
  v=self.endpoint(F)
  if yes:self.accept.add(v)
  else:self.accept.discard(v)
 def reset(self,positive):self.accept={self.endpoint(F) for F in positive}
 def compile(self):
  key=(len(self.nodes),tuple(sorted(self.accept)))
  if self.cached is not None and self.cached[0]==key:return self.cached[1]
  q=self.fixed or len(self.nodes)
  stay=(0,)*5+(1,)+(1,)*5;advance=(0,)*5+(2,)+(1,)*5
  def step(v,a):
   if a==0:return N.Row(0,advance)
   if a==3:return N.Row(q if v in self.accept else q+1,stay)
   if v>=len(self.nodes) or a-1 not in self.nodes[v]:return N.Row(q+1,stay)
   return N.Row(self.nodes[v][a-1],advance)
  rows=tuple(step(v,a) for v in range(q) for a in range(4) for _ in range(243))
  E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
  self.cached=(key,(E,q,rows));return self.cached[1]
def whole(T,F,yes,w):
 E,q,rows=T.compile();M=N.Machine(unmark(F),5,q,lambda s,a,W:rows[N.scan_index(s,a,W)])
 hist=[P.snap(M)];used=[]
 def norm(s):return ('Y' if s==q else 'N') if s>=q else s
 while M.s<q:
  a=N.read_input(M.F,M.h);W=tuple(z.get(h,0) for z,h in zip(M.tapes,M.head));rr=rows[N.scan_index(M.s,a,W)]
  used.append((M.s,a,W,norm(rr.dest),tuple(rr.actions)));M.step();hist.append(P.snap(M))
 assert (M.s==q)==yes and M.t==len(F)+1
 rec=P.build(E,unmark(F),hist,1,unmark(w) if yes else None);z=packet(rec);assert qcheck(E,mark((1,)),F,bytearray(),z,(q,rows))
 view=(tuple((t,norm(s),h,H,C) for t,s,h,H,C in hist),tuple(used))
 return bytes(z),view,E,rec
@dataclass
class Obs:
 F:bytes;yes:bool;w:bytes;owner:int;z:bytes;view:object
def cnf(C):return bytes(mark(N.encode_formula(C)))
f0=cnf([[(0,1)]]);f10=cnf([[(0,0)]]);f11=cnf([[(0,1)],[(0,0),(0,1)]]);bad=cnf([[]])
w0=bytes(mark((1,)));w10=bytes(mark((0,)))
def phi(j,B):
 if j==0:return f0
 if j==1:return f11 if B[0].view[0][-1][1]=='Y' else f10
 if j==2:return B[1].F
 return bad if B[2].view[0][-1][1]=='Y' else f0
def obs(T,F,yes,w,owner):
 z,v,_,_=whole(T,F,yes,w);return Obs(F,yes,w,owner,z,v)
def candidate(T,B):
 E,q,rows=T.compile();assert all(qcheck(E,mark((1,)),x.F,bytearray(),x.z,(q,rows)) for x in B)
 out=[]
 if decode(E,B[1].F,mark((1,)),B[1].z,(q,rows)).yes and not B[0].yes:out.append((0,w0))
 if not B[2].yes:out.append((2,w0 if B[2].F==f11 else w10))
 return out
def repair(fixed):
 T=Trie(fixed);B=[];k=4;vectors=[];stable=prom=duplicates=0
 while True:
  for j in range(len(B),k):
   F=phi(j,B);owner=next((i for i,x in enumerate(B) if x.F==F),j)
   if owner<j:
    x=B[owner];yes=x.yes;w=x.w;duplicates+=1
   else:yes=False;w=b''
   T.set(F,yes);B.append(obs(T,F,yes,w,owner))
  for j,x in enumerate(B):
   y=obs(T,x.F,x.yes,x.w,x.owner)
   assert x.view==y.view
   if fixed:assert x.z==y.z
   B[j]=y;stable+=1
  bits=tuple(int(x.yes) for x in B)
  if vectors:assert vectors[-1]<bits
  vectors.append(bits)
  fail=[(B[j].owner,w) for j,w in candidate(T,B) if not B[j].yes and val(B[j].F,w)]
  if not fail:break
  i,w=min(fail);F=B[i].F;keep=B[:i]
  T.reset([x.F for x in keep if x.yes]+[F]);B=keep+[obs(T,F,True,w,i)];prom+=1
 assert vectors==[(0,0,0,0),(0,1,1,0),(1,0,0,1),(1,1,1,0)]
 assert not whole(T,f10,False,b'')[3].yes
 return prom,stable,duplicates,len(T.nodes),len(T.compile()[0])
for q in (0,64):
 print('causal actual trie repair',q,repair(q),flush=True)
try:
 repair(32)
 raise AssertionError('should exceed capacity')
except ValueError as e:
 assert str(e)=='fixed capacity'
 print('undersized fixed state budget rejected')
TT=Trie()
for j in (1,2):TT.set(cnf([[(0,0),(0,1)]]*j),True)
E,q,rows=TT.compile()
for j in range(1,q+2):
 F=cnf([[(0,0),(0,1)]]*j);w=mark((0,));assert val(F,w)
 M=N.Machine(unmark(F),5,q,lambda s,a,W:rows[N.scan_index(s,a,W)])
 hist=[P.snap(M)]
 while M.s<q:M.step();hist.append(P.snap(M))
 if M.s==q+1:
  rec=P.build(E,unmark(F),hist,1,None);z=packet(rec)
  assert qcheck(E,mark((1,)),F,b'',z,(q,rows)) and not qcheck(E,mark((1,)),F,w,z,(q,rows))
  print('actual code-inspecting trie escape',q,j,len(F),len(z));break
else:raise AssertionError('escape needed')
