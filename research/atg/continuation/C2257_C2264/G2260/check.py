"""Actual parser gate linearization, integer Schur proof and side-local path factors."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from dataclasses import replace
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2209_C2216/ROOT2215/check.py';env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2215)')[0],env)
Q,N,parser,bits=map(env.get,('Q','N','parser','bits'))
def anf(fn,k):
 a=[int(fn(*(i>>j&1 for j in range(k)))) for i in range(1<<k)]
 for j in range(k):
  for S in range(1<<k):
   if S>>j&1:a[S]-=a[S^(1<<j)]
 return a
def linearize(c,xi):
 g=len(c.g);A=[[0]*g for _ in range(g)];b=[0]*g
 for i,(ins,fn) in enumerate(c.g):
  for S,v in enumerate(anf(fn,len(ins))):
   if not v:continue
   if not S:b[i]+=v;continue
   ids=[j for j in range(len(ins)) if S>>j&1]
   lead=max(ids,key=lambda j:ins[j])
   for j in ids:
    if j!=lead:v*=xi[ins[j]]
   if ins[lead]<c.n:b[i]+=v*xi[ins[lead]]
   else:
    j=ins[lead]-c.n;assert j<i;A[i][j]+=v
 L=[[int(i==j)-A[i][j] for j in range(g)]for i in range(g)]
 return L,b
def solve(L,b):
 y=[]
 for i,a in enumerate(L):
  assert a[i]==1 and not any(a[i+1:])
  y.append(b[i]-sum(x*z for x,z in zip(a[:i],y)))
 return y
def inverse(L):
 return list(map(list,zip(*(solve(L,[int(i==j) for i in range(len(L))]) for j in range(len(L))))))
def tr(A):return list(zip(*A))
def mul(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def eye(n):return [[int(i==j) for j in range(n)]for i in range(n)]
def rank(A,p):
 A=[[x%p for x in r]for r in A];r=0
 for j in range(len(A[0])):
  k=next((k for k in range(r,len(A)) if A[k][j]),None)
  if k is None:continue
  A[k],A[r]=A[r],A[k];u=pow(A[r][j],-1,p);A[r]=[x*u%p for x in A[r]]
  for k in range(r+1,len(A)):
   u=A[k][j];A[k]=[(a-u*b)%p for a,b in zip(A[k],A[r])]
  r+=1
 return r
def border(L,b,t):
 g=len(L);c=[int(i==t) for i in range(g)];M=[r+[x] for r,x in zip(L,b)]+[c+[0]]
 y=solve(L,b);V=inverse(L)
 assert mul(L,V)==mul(V,L)==eye(g)
 # explicit integral unimodular matrices
 P=eye(g+1);P[-1]=[-x for x in V[t]]+[1]
 R=eye(g+1)
 for i,x in enumerate(y):R[i][-1]=-x
 D=mul(mul(P,M),R)
 assert D==[r+[0] for r in L]+[[0]*g+[-y[t]]]
 W=[r+[0] for r in V]+[[0]*g+[1]]
 assert mul(W,D)==[r+[0] for r in eye(g)]+[[0]*g+[-y[t]]]
 for p in (2,3,5):assert rank(M,p)==g+int(y[t]%p!=0)
 return y,V,M
P=Q.P;q=1;rr=[N.Row(q,tuple(w)+(1,)+(1,)*5) for a in range(4) for w in product(range(3),repeat=5)]
E=N.serialize(rr,q,5);parsed=N.parse(E,5)
def packet(F,a):
 q,r=parsed;M=N.Machine(F,5,q,lambda s,a,w:r[N.scan_index(s,a,w)])
 h=[P.snap(M)];M.step();h.append(P.snap(M));z=P.build(E,F,h,1,a)
 assert P.check_q(E,Q.mark(F),Q.mark((1,)),bytearray(),z,parsed)
 b=Q.packet(z);assert Q.qcheck(E,Q.mark((1,)),Q.mark(F),bytearray(),b,parsed)
 return z,len(b)
rawchecks=full=packbits=borderchecks=0;maxinv=0;forged=0
for T,m in ((5,1),(6,2)):
 c,F,t,o=parser(T,m)
 n0=c.n;t0=t-n0
 rs=[N.encode_formula((((m-1,1),),)),N.encode_formula((((m-1,0),),)),(1,)*(3*T)]
 rec=None
 for raw in rs:
  for w in product((0,1),repeat=m):
   z=c.assignment(tuple(raw)+w+bits(3,1)+bits(3,0)) # actual always-valid mixed baseline
   assert N.raw_verify(F,z);rawchecks+=1
   rec,bits0=packet(F,z);full+=1;packbits+=bits0
   actual=tuple(Q.unmark(rec.assignment)) if hasattr(Q,'unmark') else tuple(P.unmark(rec.assignment))
   # read actual gate assignment from physical original record
   assert actual==z
   L,b=linearize(c,actual);y,V,M=border(L,b,t0)
   assert y==list(actual[n0:]) and y[t0]==Q.val(bytes(Q.mark(raw)),bytes(Q.mark(w)))
   maxinv=max(maxinv,max(abs(x) for row in V for x in row));borderchecks+=1
   # Deliberately wrong supplied gate bit: true circuit equations reject.
   # Unit triangular system still solves; search for an output-changing one.
   for j in range(n0,len(z)):
    bad=z[:j]+(1-z[j],)+z[j+1:]
    L0,b0=linearize(c,bad);y0=solve(L0,b0)
    if y0[t0]!=y[t0]:
     assert not N.raw_verify(F,bad);forged+=1;break
 print('actual parser gates',len(c.g),'raw bits',len(F),'rank checks so far',borderchecks,flush=True)
assert forged>0
print('actual raw controls',rawchecks,'full physical Q',full,'packet bits',packbits,'exact borders',borderchecks,'forged actual output-changing coefficient cases',forged,'max abs inverse entry',maxinv,flush=True)
# Side-local path decomposition. Edge (start,end,color,coefficient table).
def pathlist(edges,start,end):
 if start==end:return [()]
 return [(e,)+p for e in edges if e[0]==start and e[1]<=end for p in pathlist(edges,e[1],end)]
def prod(xs):
 z=1
 for x in xs:z*=x
 return z
def key(path):
 return (path[0][2],tuple(path[i][0] for i in range(1,len(path)) if path[i-1][2]!=path[i][2]))
def segment_sum(edges,a,b,color,label):
 return sum(prod(e[3][label] for e in p) for p in pathlist([e for e in edges if e[2]==color],a,b) if p)
def factor(edges,k,x,w,s,t):
 color,split=k;v=[s]+list(split)+[t];R=C=1
 for i in range(len(v)-1):
  c=color^(i&1);z=segment_sum(edges,v[i],v[i+1],c,x if c==0 else w)
  if c==0:R*=z
  else:C*=z
 return R,C
rng=random.Random(2260);charts=0;cells=0;maxswitch=0;maxpaths=0
for n in range(3,8):
 for _ in range(30):
  edges=[]
  for i in range(n):
   for j in range(i+1,n):
    for c in (0,1):
     if rng.randrange(4)==0:edges.append((i,j,c,tuple(rng.randrange(-2,3) for a in range(4))))
  paths=pathlist(edges,0,n-1)
  if not paths:continue
  keys=set(key(p) for p in paths);B=set(v for c,sp in keys for v in sp);r=max(len(sp) for c,sp in keys)
  assert len(keys)<=2*sum(len(B)**j for j in range(r+1))
  for x,w in product(range(4),repeat=2):
   d=sum(prod(e[3][x if e[2]==0 else w] for e in p) for p in paths)
   assert d==sum(R*C for k in keys for R,C in [factor(edges,k,x,w,0,n-1)])
   cells+=1
  charts+=1;maxswitch=max(maxswitch,r);maxpaths=max(maxpaths,len(paths))
print('side-local switch charts',charts,'exact integer cells',cells,'max switches',maxswitch,'max paths',maxpaths,flush=True)
# Actual old raw unit formula equality chain. Each factor in F2 is sum of
# one row-local and one column-local parallel edge; unbounded alternations.
eqtests=0
for n in range(1,7):
 M=[]
 for f in product((0,1),repeat=n):
  raw=N.encode_formula(tuple(((i,b),) for i,b in enumerate(f)));row=[]
  for w in product((0,1),repeat=n):
   t=prod((1+a+b)%2 for a,b in zip(f,w))
   assert t==Q.val(bytes(Q.mark(raw)),bytes(Q.mark(w)))==int(f==w)
   row.append(t);eqtests+=1
  M.append(row)
 assert rank(M,2)==1<<n
 print('actual raw equality path chain',n,'rank',rank(M,2),'parallel paths',1<<n,'max switches',n-1,flush=True)
print('actual raw equality historical Val checks',eqtests,flush=True)
