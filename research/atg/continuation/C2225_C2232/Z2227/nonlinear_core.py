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
