from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2129_C2136/Z2131'))
from moment_er import solve_moment,ER,and_clauses,xor_clauses
def idx(l):
 assert l!=0
 return 2*(abs(l)-1)+int(l>0)
def mask(c):return sum(1<<i for i in set(map(idx,c)))
def car(n):return 0 if not n else 1<<(n-1)
def pack(v,w):return sum(x<<(i*w) for i,x in enumerate(v))
def unpack(x,n,w):
 out=[]
 for _ in range(n):out.append(x&((1<<w)-1));x>>=w
 assert x==0
 return out
def records(A):
 r={}
 for m,(z,a,b,C) in A.A.gates.items():
  r[z]=('zero' if not m else 'xor',a,b)
 r[A.one]=('one',0,0)
 for op,tab in [('and',A.ag),('xor',A.xg)]:
  for (a,b),z in tab.items():
   assert z not in r;r[z]=(op,a,b)
 return r
def clauses(op,a,b,z):
 # Exact Lean gateCNF order (duplicates allowed; raw clauses as masks).
 if op=='zero':return [frozenset((-z,))]
 if op=='one':return [frozenset((z,))]
 if op=='and':return list(map(frozenset,[(-a,-b,z),(a,-z),(b,-z)]))
 assert op=='xor'
 return list(map(frozenset,[(a,b,-z),(a,-b,z),(-a,b,z),(-a,-b,-z)]))
def prepare(A,g):
 assert A.check_defs()>0
 P=A.P;old=list(P.base);oldW=A.A.initial_width;rs=records(A)
 assert len(rs)==A.A.next-1-A.n
 fresh=[]
 for z in range(oldW+1,A.A.next):
  op,a,b=rs[z]
  assert op in ('zero','one') or 0<a<z and 0<b<z
  fresh+=clauses(op,a,b,z)
 assert set(fresh)==set(P.defs)
 new=old+fresh;ind={c:i+len(old) for i,c in enumerate(fresh)}
 B=[mask(c) for c in new];rows=[]
 for i,(c,data) in enumerate(zip(P.lines,P.data)):
  tag,*args=data;m=mask(c)
  if tag=='input':
   assert c==old[args[0]];r=[m,0,args[0],0,0]
  elif tag=='def':
   assert c==P.defs[args[0]];r=[m,0,ind[c],0,0]
  elif tag=='res':r=[m,1,args[0],args[1],idx(args[2])]
  elif tag=='weak':r=[m,2,args[0],0,0]
  else:raise AssertionError(tag)
  rows.append(r)
 assert not P.lines[g];G=[g,0]
 cap=2*(A.A.next-1)
 W=max(1,*(x.bit_length() for x in B+list(__import__("itertools").chain.from_iterable(rows))+G))
 # Reflection's exact semantic bit relation and numeric fields fit.
 assert all(b.bit_length()<=cap for b in B)
 for j,(m,t,x,y,p) in enumerate(rows):
  assert m.bit_length()<=cap
  if t==0:assert x<len(B) and m==B[x]
  elif t==1:
   assert x<j and y<j and rows[x][0]&(1<<p) and rows[y][0]&(1<<(p^1))
   assert m==((rows[x][0]&~(1<<p))|(rows[y][0]&~(1<<(p^1))))
  elif t==2:assert x<j and (rows[x][0]&m)==rows[x][0]
  else:raise AssertionError(t)
 assert rows[g][0]==0
 bpack=pack(B,W);rpack=pack(list(__import__("itertools").chain.from_iterable(rows)),W);gpack=pack(G,W)
 assert unpack(bpack,len(B),W)==B and unpack(rpack,5*len(rows),W)==list(__import__("itertools").chain.from_iterable(rows)) and unpack(gpack,2,W)==G
 proof=(car(len(rows)),car(W),bpack,car(len(B)),rpack,cap)
 goal=(car(1),car(W),rpack,car(len(rows)),gpack)
 assert proof[0].bit_length()==len(rows) and proof[1].bit_length()==W and proof[3].bit_length()==len(B)
 assert goal[0].bit_length()==1 and goal[3].bit_length()==len(rows)
 return proof,goal,(oldW,A.A.next-1,len(old),len(P.defs),len(fresh),len(rows),g,W,cap),B,rows,G
