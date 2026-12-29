"""Common shared gauge equivariance and actual asymmetric Val-gate obstruction."""
from pathlib import Path
from itertools import product
from dataclasses import replace
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2233_C2240/G2236/check.py'
e={'__file__':str(p)};exec(p.read_text().split('rng=random.Random(2236)')[0],e)
rank=e['rank']
p=C/'C2209_C2216/ROOT2215/check.py'
env={'__file__':str(p)};exec(p.read_text().split('rng=random.Random(2215)')[0],env)
Q,N,parser,bits,B=map(env.get,('Q','N','parser','bits','B'))
def xor(xs):
 z=0
 for x in xs:z^=x
 return z
def swap(u,x,r):
 # e0 fixed; swap each e_i/f_i if u_i=1.
 for i in range(r):
  a=1+i;b=1+r+i
  if u>>i&1 and ((x>>a)^(x>>b))&1:x^=(1<<a)|(1<<b)
 return x
def independent(xs):return rank(xs)==len(xs)
def matrixrank(M):
 return rank([sum(x<<i for i,x in enumerate(row)) for row in M])
rng=random.Random(2252);cnt=0
# Entire moving ambient unions are full even though base intersection one.
for r in (1,2,3,4,5,8,16,32,64):
 U=[1]+[1<<(i+1) for i in range(r)]
 V=[1]+[1<<(r+i+1) for i in range(r)]
 assert rank(U)==rank(V)==r+1 and rank(U+V)==2*r+1
 assert rank([swap(u,x,r) for u in (0,(1<<r)-1) for x in U])==2*r+1
 assert rank([swap(u,x,r) for u in (0,(1<<r)-1) for x in V])==2*r+1
 for _ in range(80):
  xs=[xor(x for x in U if rng.randrange(2)) for j in range(rng.randrange(4))]
  ys=[xor(x for x in V if rng.randrange(2)) for j in range(rng.randrange(4))]
  u=rng.randrange(1<<r)
  z=[swap(u,x,r) for x in xs+ys]
  assert [swap(u,x,r) for x in z]==xs+ys
  assert independent(z)==independent(xs+ys)
  cnt+=1
 # complete one-vector row/column flags for small base spaces: joint u depends
 # on both row and column, but rank matrix remains flag with rank at most2.
 if r<=5:
  A=[xor(x for i,x in enumerate(U) if a>>i&1) for a in range(1<<(r+1))]
  Bv=[xor(x for i,x in enumerate(V) if b>>i&1) for b in range(1<<(r+1))]
  M=[]
  for i,a in enumerate(A):
   row=[]
   for j,b in enumerate(Bv):
    u=(i*j+i+j)&((1<<r)-1)
    z=independent([swap(u,a,r),swap(u,b,r)])
    assert z==independent([a,b])
    # both nonzero and not both the common line
    assert z==bool(a and b and not (a==1 and b==1))
    row.append(int(z))
   M.append(row)
  assert matrixrank(M)==2
  print('moving common gauge dimension',r,'ambient union',2*r+1,'base overlap1','complete flag matrix',len(M),'rank',matrixrank(M),flush=True)
print('arbitrary joint-gauge private list controls',cnt,flush=True)
# Same shear over exact integer/prime-power ring: G(t)=I+tN, inverse I-tN.
# e0=(1,0), rank detector of two columns is determinant.
def matmul(A,B,M):return tuple(tuple(sum(x*y for x,y in zip(row,col))%M for col in zip(*B)) for row in A)
def det2(A,M):return (A[0][0]*A[1][1]-A[0][1]*A[1][0])%M
ic=0
for M in (2,3,4,8,9,25,256):
 for t in range(M):
  G=((1,0),(t,1));H=((1,0),((-t)%M,1))
  assert matmul(G,H,M)==matmul(H,G,M)==((1,0),(0,1))
  for b in range(M):
   X=((1,1),(0,b));Y=matmul(G,X,M)
   assert det2(Y,M)==b and det2(((1,1),(0,t)),M)==t
   ic+=1
print('integer/prime-power common gauge determinant controls',ic,flush=True)
# Actual historical parser + explicit rank circuit, canonical diagnostic labels.
def chart(T,m,common,mixed):
 c,old,t,oldout=parser(T,m)
 one=c.gate((),lambda:1);zero=c.gate((),lambda:0)
 if common:
  # private base row e0, private base col e0+w0*e1
  # both undergo exactly same joint Val shear
  a0,a1=one,t;b0,b1=one,c.gate((t,3*T),lambda a,b:a^b)
 else:
  # one shared jointly computed actual gate t drives only column gauge.
  a0,a1=one,zero;b0,b1=one,t
 flag=c.gate((a0,a1,b0,b1),lambda a,b,c,d:(a&d)^(b&c))
 if mixed:
  xs=tuple(range(3*T+m,3*T+m+3));ys=tuple(range(3*T+m+3,3*T+m+6))
  def rel(f,*bs):
   a=sum(b<<i for i,b in enumerate(bs[:3]));d=sum(b<<i for i,b in enumerate(bs[3:]))
   return a<5 and d<5 and B(f,a,d)
  o=c.gate((flag,)+xs+ys,rel)
 else:o=flag
 return c,c.emit(o),t,flag
P=Q.P;q=1;rows=[N.Row(q,tuple(w)+(1,)+(1,)*5) for a in range(4) for w in product(range(3),repeat=5)]
E=N.serialize(rows,q,5);parsed=N.parse(E,5)
def packet(F,a):
 q,rr=parsed;M=N.Machine(F,5,q,lambda s,a,w:rr[N.scan_index(s,a,w)])
 h=[P.snap(M)];M.step();h.append(P.snap(M));r=P.build(E,F,h,1,a)
 assert P.check_q(E,Q.mark(F),Q.mark((1,)),bytearray(),r,parsed)
 z=Q.packet(r);assert Q.qcheck(E,Q.mark((1,)),Q.mark(F),bytearray(),z,parsed)
 return r,len(z)
rawchecks=full=reuse=bitsfull=0;maxraw=0;copychecks=0
for common in (True,False):
 for mixed in (False,True):
  T,m=5,1;c,F,t,flag=chart(T,m,common,mixed);maxraw=max(maxraw,len(F));r=None;M=[];actual=[]
  rs=[N.encode_formula((((0,1),),)),N.encode_formula((((0,0),),)),(1,)*15]
  for raw in rs:
   row=[];truth=[]
   for w in ((0,),(1,)):
    tv=int(Q.val(bytes(Q.mark(raw)),bytes(Q.mark(w))))
    expected=w[0] if common else tv
    row.append(expected);truth.append(tv)
    cnt=0
    for x in range(8 if mixed else 1):
     a=c.assignment(tuple(raw)+w+bits(3,x)+bits(3,0))
     assert a[t]==tv and a[flag]==expected
     hit=N.raw_verify(F,a);assert hit==(x<5 and B(expected,x,0) if mixed else expected);rawchecks+=1
     if mixed and x==1:assert hit
     if hit:
      cnt+=1
      if r is None:r,z=packet(F,a);full+=1;bitsfull+=z
      else:
       rr=replace(r,assignment=Q.mark(a));assert rr.trace is r.trace and rr.clock is r.clock and N.raw_verify(F,Q.unmark(rr.assignment));reuse+=1
       rA=Q.unmark(rr.assignment);assert rA[t]==tv and rA[flag]==expected;copychecks+=1
    if mixed:assert cnt==2+2*expected
   M.append(row);actual.append(truth)
  assert (M==actual)==(not common)
  print('actual parser gauge common',common,'mixed',mixed,'rank flags',M,'literal Val',actual,'raw bits',len(F),flush=True)
print('actual raw checks',rawchecks,'full old Q',full,'same-record assignment substitutions',reuse,'copied gate bit checks',copychecks,'full packet bits',bitsfull,'max raw bits',maxraw,flush=True)
