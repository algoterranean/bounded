"""Paid nonlinear-selector quotient, actual raw CNF, original Q diagnostics."""
from pathlib import Path
from itertools import product
from dataclasses import replace
import random,sys
base=Path(__file__).resolve().parents[2]
p=base/'C2209_C2216/G2212/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2212)')[0],env)
Q,N=env['Q'],env['N']
parity,mat,linear,identity,inverse,reduce_xor,contradiction,verify,Circuit,bits,rawlabels,yes,packet=(
 env[k] for k in ('parity','mat','linear','identity','inverse','reduce_xor','contradiction','verify','Circuit','bits','rawlabels','yes','packet'))
# edge (i,j,A,b,B,L,table), B rows on k defect bits, L controls over m bits
def edge(i,j,m,A=None,b=0,B=None,L=(),table=(0,)):
 return i,j,tuple(identity(m)[0] if A is None else A),b,tuple((0,)*m if B is None else B),tuple(L),tuple(table)
def dims(e):return max((a.bit_length() for a in e[4]),default=0)
def apply(e,x):
 i,j,A,b,B,L,table=e
 return mat(A,x)^b^mat(B,table[mat(L,x)])
def data(m,v,edges):
 off=[];D=m
 for e in edges:off.append(D);D+=dims(e)
 def add_def(P,e,l):
  A,b,B=e[2:5];X,c=P
  return tuple(a^(d<<off[l]) for a,d in zip(linear(A,X),B)),mat(A,c)^b
 def rev_def(P,e,l):
  X,c=P;A,b,B=e[2:5];Ai=inverse((A,0))[0]
  return linear(Ai,tuple(a^(d<<off[l]) for a,d in zip(X,B))),mat(Ai,c^b)
 P={0:identity(m)};used=[]
 while len(P)<v:
  for l,e in enumerate(edges):
   i,j=e[:2]
   if i in P and j not in P:P[j]=add_def(P[i],e,l);used.append(l);break
   if j in P and i not in P:P[i]=rev_def(P[j],e,l);used.append(l);break
  else:raise ValueError('disconnected')
 eq=[];controls=[]
 for l,e in enumerate(edges):
  i,j,A,b,B,L,table=e;R,c=add_def(P[i],e,l)
  if l not in used: eq.extend((r^p,(c^d)>>k&1) for k,(r,p) in enumerate(zip(R,P[j][0])) for d in (P[j][1],))
  # nonlinear inputs as affine forms on root+defects
  controls.append((linear(L,P[i][0]),mat(L,P[i][1]),off[l],dims(e),table))
 return D,P,eq,controls
def reduce(basis,a,b):
 while a:
  j=a.bit_length()-1
  if j not in basis:break
  x,y=basis[j];a^=x;b^=y
 return a,b
def echelon(eq):
 basis={}
 for a,b in eq:
  x,y=reduce(basis,a,b)
  if x:basis[x.bit_length()-1]=x,y
  elif y:return None
 return basis
def selector(eq,controls):
 B=echelon([(a,0) for a,b in eq]);assert B is not None
 chosen=[]
 for L,c,o,k,table in controls:
  for a in L:
   x,y=reduce(B,a,0)
   if x:B[x.bit_length()-1]=x,0;chosen.append(a)
 return chosen
def branch(eq,controls,sel,t):
 ext=eq+[(a,t>>i&1) for i,a in enumerate(sel)]
 B=echelon(ext)
 if B is None:return ext
 for L,c,o,k,table in controls:
  index=0
  for i,a in enumerate(L):
   x,y=reduce(B,a,c>>i&1);assert x==0
   index|=y<<i
  z=table[index]
  ext.extend((1<<(o+i),z>>i&1) for i in range(k))
 return ext
def solve(m,v,edges,chosen=None):
 D,P,eq,ctrl=data(m,v,edges)
 if chosen is not None:ctrl=[ctrl[i] for i in chosen]
 initial=contradiction(D,eq)
 if initial is not None:return D,None,[initial],P,eq,ctrl
 sel=selector(eq,ctrl);certs=[]
 for t in range(1<<len(sel)):
  q=branch(eq,ctrl,sel,t);certs.append(contradiction(D,q))
 return D,sel,certs,P,eq,ctrl
def check_cert(m,v,edges,sel,certs,chosen=None):
 D,P,eq,ctrl=data(m,v,edges)
 if chosen is not None:
  if any(i<0 or i>=len(ctrl) for i in chosen):return False
  ctrl=[ctrl[i] for i in chosen]
 if sel is None:return len(certs)==1 and verify(D,eq,certs[0])
 # pay actual explicit list: require exact canonical selector and branch count
 if echelon(eq) is None or sel!=selector(eq,ctrl) or len(certs)!=(1<<len(sel)):return False
 return all(verify(D,branch(eq,ctrl,sel,t),w) and w.bit_count()<=D+1 for t,w in enumerate(certs))
def figure(m,conflict):
 # tree identity; affine chords force every apparent control x_j=x_1.
 # nonlinear chords are shears with x0 changed, preserve all control bits.
 v=2;edges=[edge(0,1,m)]
 for j in range(2,m):
  A=list(identity(m)[0]);A[0]^=(1<<1)|(1<<j)
  edges.append(edge(1,0,m,A))
 for j in range(2,m):
  B=(1,)+(0,)*(m-1)
  edges.append(edge(1,0,m,B=B,L=(2,1<<j),table=(0,0,0,1)))
 B=(1,)+(0,)*(m-1)
 edges.append(edge(1,0,m,B=B,L=(2,4),table=(int(conflict),int(conflict),int(conflict),int(not conflict))))
 return v,edges
def val(edges,z):return all(apply(e,z[e[0]])==z[e[1]] for e in edges)
def encode(m,v,edges,mixed=False):
 c=Circuit(m*v+(6 if mixed else 0));tests=[]
 def xor(xs):
  if not xs:return c.gate((),lambda:0)
  z=xs[0]
  for w in xs[1:]:z=c.gate((z,w),lambda a,b:a^b)
  return z
 for e in edges:
  i,j,A,b,B,L,table=e
  controls=[xor([i*m+l for l in range(m) if a>>l&1]) for a in L]
  defects=[c.gate(tuple(controls),lambda *x,k=k,tab=table:(tab[sum(b<<j for j,b in enumerate(x))]>>k)&1) for k in range(dims(e))]
  for k,a in enumerate(A):
   z=xor([i*m+l for l in range(m) if a>>l&1]+[u for l,u in enumerate(defects) if B[k]>>l&1])
   tests.append(c.gate((z,j*m+k),lambda a,d,b=(b>>k)&1:(a^d)==b))
 if not mixed:c.C.extend(((x,1),) for x in tests)
 else:
  t=tests[0]
  for x in tests[1:]:t=c.gate((t,x),lambda a,b:a and b)
  def rel(t,*bs):
   a=sum(b<<i for i,b in enumerate(bs[:3]));d=sum(b<<i for i,b in enumerate(bs[3:]))
   return a<5 and d<5 and (a!=d if t or (a<3 and d<3) else a==d and a>=3)
  o=c.gate((t,)+tuple(range(m*v,m*v+6)),rel);c.C.append(((o,1),))
 return c
for m in (3,4,8,12,24,48):
 for conflict in (False,True):
  v,E=figure(m,conflict);D,sel,cs,P,eq,ctrl=solve(m,v,E)
  assert sel is not None and len(sel)==1
  assert check_cert(m,v,E,sel,cs)==conflict
  print('family',m,'vertices',v,'edges',len(E),'D',D,'distinct raw controls',m-1,'quotient h',len(sel),'negative',conflict,'cert sizes',[None if w is None else w.bit_count() for w in cs],flush=True)
# Negative proof uses only two nonlinear chord guards, retaining all linear
# equations, deliberately dropping irrelevant guards (sound relaxation).
# No affine control-equality chords here: full h grows linearly in m.
for m in (4,8,24,48):
 v,E=figure(m,True);E=[E[0]]+E[m-1:]
 D,P,eq,ctrl=data(m,v,E);h=len(selector(eq,ctrl))
 chosen=[1,len(E)-1] # same nonlinear input x1 & x2, opposite output
 _,sel,cs,*_=solve(m,v,E,chosen)
 assert h==m-1 and len(sel)==2 and check_cert(m,v,E,sel,cs,chosen)
 assert not check_cert(m,v,E,sel,cs,[1])
 print('selected-guard family',m,'full h',h,'proof h',len(sel),'leaves',len(cs),'certificate rows',[x.bit_count() for x in cs],flush=True)
rng=random.Random(2220);networks=0;labels=0;neg=0
for m in (2,3):
 for _ in range(50):
  v=3;E=[edge(0,1,m),edge(1,2,m)]
  for z in range(3):
   i,j=rng.sample(range(v),2);A=list(identity(m)[0]);a,b=rng.sample(range(m),2);A[a]^=1<<b
   B=tuple(rng.randrange(2) for _ in range(m));L=(1<<rng.randrange(m),1<<rng.randrange(m))
   E.append(edge(i,j,m,A,rng.randrange(1<<m),B,L,tuple(rng.randrange(2) for _ in range(4))))
  D,sel,cs,P,eq,ctrl=solve(m,v,E)
  negative=check_cert(m,v,E,sel,cs);truth=False
  for z in product(range(1<<m),repeat=v):
   truth|=val(E,z);labels+=1
  assert negative!=truth
  networks+=1;neg+=negative
print('random nonlinear networks',networks,'all vertex-label tuples',labels,'negative',neg,flush=True)
E0,parsed=yes();rawtests=0;full=0;reuse=0;maxraw=0
for conflict in (False,True):
 m=3;v,E=figure(m,conflict);D,sel,cs,*_=solve(m,v,E)
 for mixed in (False,True):
  C=encode(m,v,E,mixed);F=C.raw();maxraw=max(maxraw,len(F));r=None
  for z in product(range(1<<m),repeat=v):
   if mixed and z[0]!=z[1]:continue
   cnt=0
   for x in range(8 if mixed else 1):
    a=C.assignment(rawlabels(m,z)+(bits(3,x)+bits(3,0) if mixed else ()))
    hit=N.raw_verify(F,a);rawtests+=1
    assert hit==(x<5 and (x in (1,2,3,4) if val(E,z) else x in (1,2)) if mixed else val(E,z))
    if hit:
     cnt+=1
     if r is None:r=packet(E0,parsed,F,a);full+=1
     else:
      rr=replace(r,assignment=Q.mark(a));assert rr.trace is r.trace and rr.clock is r.clock and N.raw_verify(F,Q.unmark(rr.assignment));reuse+=1
   if mixed:assert cnt==2+2*val(E,z)
 print('actual family negative',conflict,'raw controls so far',rawtests,flush=True)
print('actual raw checks',rawtests,'full Q',full,'same-record substitutions',reuse,'max raw bits',maxraw)
# Real raw syntactic relaxation proof receipt: negative block is generated
# exactly, no implication assumed for an arbitrary other raw F.
def prefix_receipt(F,m,v,E,sel,cs,chosen=None):
 try:
  block=encode(m,v,E).raw()
  return tuple(F[:len(block)])==block and check_cert(m,v,E,sel,cs,chosen)
 except (ValueError,StopIteration,IndexError,AssertionError):
  return False
m=3;v,E=figure(m,True);D,sel,cs,*_=solve(m,v,E)
B=encode(m,v,E).raw();n=0
for clause in (((0,1),),((1,0),(2,1)),((200,1),),()):
 F=B+N.encode_formula((clause,))
 assert prefix_receipt(F,m,v,E,sel,cs)
 assert not prefix_receipt(F[3:],m,v,E,sel,cs)
 assert not prefix_receipt(F,m,v,E,sel,cs[:-1])
 assert not prefix_receipt(F,m,v,E,sel,[cs[0]^1]+cs[1:])
 n+=4
print('actual prefix receipt mutation controls',n,flush=True)
