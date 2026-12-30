"""Actual C1201 raw CNF and packed Q for the G1441 mixed slice.
No invocation of a hypothetical W; its section is conditional."""
from pathlib import Path
from itertools import product
from dataclasses import replace
from fractions import Fraction
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def B(t,i,j):return int(i!=j) if t or (i<3 and j<3) else int(i==j and i>=3)

class Circuit:
 def __init__(self,n):self.n=n;self.g=[];self.clauses=[]
 def gate(self,ins,fn):
  o=self.n+len(self.g);self.g.append((ins,fn))
  # forbid wrong output for each input tuple, even repeated inputs
  for t in product((0,1),repeat=len(ins)):
   self.clauses.append(tuple((v,1-b) for v,b in zip(ins,t))+((o,int(fn(*t))),))
  return o
 def assignment(self,w):
  w=list(w)
  for ins,fn in self.g:w.append(int(fn(*(w[v] for v in ins))))
  return tuple(w)
 def emit(self,o):
  return N.encode_formula(tuple(self.clauses)+(((o,1),),))
def bits(n,i):return tuple((i>>j)&1 for j in range(n))
def intbits(x):return sum(b<<i for i,b in enumerate(x))
def make(n):
 c=Circuit(2*n+6)
 z=[c.gate((i,n+i),lambda a,b:a!=b) for i in range(n)]
 t=z[0]
 for v in z[1:]:t=c.gate((t,v),lambda a,b:a or b)
 x=tuple(range(2*n,2*n+3));y=tuple(range(2*n+3,2*n+6))
 # fixed width Boolean relation; gate fanin seven and 128 rows constant.
 o=c.gate((t,)+x+y,lambda t,*a:intbits(a[:3])<5 and intbits(a[3:])<5 and B(t,intbits(a[:3]),intbits(a[3:])))
 return c,c.emit(o),o
def yes():
 q=1
 rows=[N.Row(q,tuple(w)+(1,)+(1,)*5) for a in range(4) for w in product(range(3),repeat=5)]
 E=N.serialize(rows,q,5);return E,N.parse(E,5)
def rank(A):
 a=[list(map(Fraction,r)) for r in A];r=0
 for j in range(len(a[0])):
  i=next((i for i in range(r,len(a)) if a[i][j]),None)
  if i is None:continue
  a[r],a[i]=a[i],a[r];t=a[r][j];a[r]=[x/t for x in a[r]]
  for i in range(r+1,len(a)):
   t=a[i][j];a[i]=[x-t*y for x,y in zip(a[i],a[r])]
  r+=1
 return r
def tr(A):return list(zip(*A))
def mul(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
P=[[1,0,1,0,0],[-1,1,1,0,0],[0,-1,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]
common=[[-2,1],[1,-2]]
res=[[[6,0,0],[0,1,0],[0,0,1]],[[6,3,3],[3,0,1],[3,1,0]]]
for t in (0,1):
 A=[[B(t,i,j) for j in range(5)]for i in range(5)]
 assert mul(mul(tr(P),A),P)==[r+[0]*3 for r in common]+[[0]*2+r for r in res[t]]
 assert sum(A[i][0] for i in range(5))==2+2*t
print('common block and counts PASS')
E,parsed=yes();q,rows=parsed
for n in range(1,4):
 c,F,out=make(n);M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 hist=[Q.snap(M)];M.step();hist.append(Q.snap(M));assert M.s==q
 A=[];tests=0;full=0;reuse=0;r0=None
 for i in range(1<<n):
  row=[]
  for j in range(1<<n):
   cnt=0
   for a in range(8):
    # all genuine gate extensions uniquely defined; confirm each input
    # (including invalid labels) against the actual old raw evaluator.
    w=c.assignment(bits(n,i)+bits(n,j)+bits(3,a)+bits(3,0))
    ok=bool(N.raw_verify(F,w));assert ok==(a<5 and bool(B(i!=j,a,0)))
    assert not N.raw_verify(F,w[:out]+(1-w[out],)+w[out+1:])
    tests+=2
    if ok:
     if r0 is None or (n==1):
      r0=Q.build(E,F,hist,1,w);assert Q.check_q(E,Q.mark(F),Q.mark((1,)),bytearray(),r0,parsed);full+=1
     else:
      r=replace(r0,assignment=Q.mark(w))
      assert r.yes and r.trace is r0.trace and r.clock is r0.clock and N.raw_verify(F,Q.unmark(r.assignment));reuse+=1
     cnt+=1
   assert cnt==2+2*(i!=j)
   row.append(Fraction(cnt,4))
  A.append(row)
 assert rank(A)==1<<n and all((2*A[i][j])%2==(i==j) for i in range(1<<n) for j in range(1<<n))
 print('n',n,'N',1<<n,'raw bits',len(F),'raw tests',tests,'full Q',full,'same-trace genuine YES reuse',reuse,'rank',rank(A),'actual first terminal',M.t,flush=True)
