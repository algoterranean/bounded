from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
sys.path.insert(0,str(R/"C3121_C3128/R3121"))
import packed_q as Q,wide_alias as A
sys.path.insert(0,str(R/"C3129_C3136/D3130"))
import indexed_wide as I
sys.path.insert(0,str(R/"C3137_C3144/D3138"))
import path_access as C
import normal_access as S
from indexed_claims import Desc
N=Q.N;A.setup(N);P=A.P
ss,idx=A.states();nxt=len(ss);h=4;B=2;m=3
bodies=([[(0,False)]],[[(0,True)]],[])
keys=[(1,)+A.keycore(m,F) for F in bodies]
dif=[i for i,(a,b) in enumerate(zip(*keys[:2])) if a!=b];assert len(dif)==1
j=dif[0];pre=keys[0][:j];suf=keys[0][j+1:]
def fresh():
 global nxt
 t=nxt;nxt+=1;return t
pre_nodes=[fresh() for _ in range(len(pre)+1)]
suf_nodes=[[fresh() for _ in range(len(suf)+1)] for _ in range(B)]
groups={}
def chain(key,width):
 s=fresh();start=s;ls=[]
 for i in range(width):
  if nxt%2:fresh()
  u,v=fresh(),fresh();ls.append((s,u,v));s=u
 groups[key]=ls;return start
roots=[chain(('r',b),B*h) for b in (0,1)]
ends=[chain(('e',i),h) for i in range(B+1)]
q=nxt+1
default=N.Row(q+1,(0,)*5+(1,)*6);rows=[default]*(q*N.SCAN_D)
A.put_native(N,rows,q,ss,idx,pre_nodes[0])
def ri(s,b):return N.scan_index(s,3,(b,0,0,0,0))
def put(s,b,d,advance=False):rows[ri(s,b)]=N.Row(d,(b,0,0,0,0)+(1,2 if advance else 1,1,1,1,1))
def scan(nodes,seq):
 for i,b in enumerate(seq):put(nodes[i],b+1,nodes[i+1],True)
scan(pre_nodes,pre);assert tuple(pre[:len(keys[2])])==keys[2]
put(pre_nodes[len(keys[2])],0,ends[2])
for b in (0,1):
 put(pre_nodes[-1],b+1,roots[b])
 for i,(s,u,v) in enumerate(groups['r',b]):
  put(s,b+1,u);put(v,b+1,suf_nodes[i//h][0],True)
for i,ns in enumerate(suf_nodes):
 scan(ns,suf);put(ns[-1],0,ends[i])
for i in range(B+1):
 for s,u,v in groups['e',i]:put(s,0,u);put(v,0,q)
def rowbits(r):return bytes(N.bits(r.dest,N.width(q)))+bytes(z for a in r.actions for z in N.bits(a,2))
Rlen=N.width(q)+22
E=bytearray(b'\x01'*q+b'\x00'+rowbits(default)*(q*N.SCAN_D)+b'\x01')
for i,r in enumerate(rows):
 if r!=default:E[q+1+i*Rlen:q+1+(i+1)*Rlen]=rowbits(r)
cache={}
for i,r in enumerate(rows):
 if r not in cache:cache[r]=rowbits(r)
 assert E[q+1+i*Rlen:q+1+(i+1)*Rlen]==cache[r]
print('actual wide proof parser states',len(ss),'full code states',q,'dense bits',len(E),'rows verified',len(rows),flush=True)
def mk(F):return N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
def write(g,offset,bs):
 for i,b in enumerate(bs):
  s,u,v=groups[g][offset+i];a=g[1]+1 if g[0]=='r' else 0
  put(s,a,v if b else u)
  pos=q+1+ri(s,a)*Rlen+N.width(q)-1;E[pos]=b
  assert E[q+1+ri(s,a)*Rlen:q+1+(ri(s,a)+1)*Rlen]==rowbits(rows[ri(s,a)])
def read(g,offset=0):
 return tuple(E[q+1+ri(s,g[1]+1 if g[0]=='r' else 0)*Rlen+N.width(q)-1] for s,u,v in groups[g][offset:offset+h])
Ag=('r',keys[0][j]);Bg=('r',keys[1][j]);Ae=('e',1);Be=('e',0)

rng=Random(3138);write(Ag,h,(1,0,0,0));write(Bg,0,(1,0,0,0));write(Be,0,(0,0,0,0))
# protected A router NO; independent B end switches vary.
def get(m,body,cs,tables):
 D=C.Raw(m,body,Desc([(len(cs),cs)]),tables);F=A.alias(m,body,tables,cs)
 assert A.decode(F) is not None and D.n()==len(F)
 M=mk(F);H=[Q.snap(M)]
 while M.s<q:M.step();H.append(Q.snap(M))
 P=D.elapsed()
 assert H[P][1]==pre_nodes[0] and H[P][3][0]==1
 R0=C.Router([(row[1],row[3][0]) for row in H[P:]])
 for i,row in enumerate(H[P:]):
  assert R0.at(i)==(row[1],row[3][0])
  assert row[2]==D.n()+1 and row[3][1:]==(D.m+D.D.k+2,0,0,0)
  assert row[4]==H[P][4]
 return D,F,H,R0
D,F,H,R0=get(m,bodies[0],(2,),[(0,0,0,0)])
shape=(R0.starts,R0.runs,R0.n);total=raw=trace=clock=0
# exact independent physical encoding indexed from actual snapshots, avoids
# allocating complete quadratic packet in every branch. One full Q below.
def physical_bit(H,F,j):
 T=len(H)-1;bw=N.width(q);head=(q+2)*bw;rl=q+2+len(F)+2+15*(T+1)
 if j==head+(T+1)*rl:return 1
 if j<head:
  x,p=divmod(j,bw);return N.bits(x,bw)[p]
 t,i=divmod(j-head,rl);row=H[t]
 if i<q+2:return int(i==row[1])
 i-=q+2
 if i<len(F)+2:return int(i==row[2])
 i-=len(F)+2
 if i<5*(T+1):
  k,p=divmod(i,T+1);return int(p==row[3][k])
 i-=5*(T+1);k,p=divmod(i,2*(T+1));c,b=divmod(p,2)
 return N.bits(dict(row[4][k]).get(c,0),2)[b]
# Actual first fixed affine run covers these relative times.
assert R0.starts[0]==0 and R0.starts[1]>9 and R0.runs[0][2]!=0
seen={};reduced=[];full=[];checks=0;raw=trace=clock=0
for x in product((0,1),repeat=h):
 write(Be,0,x);k=2+x[3]
 tables=[tuple((g%2)^(r//2)^x[3] for r in range(4)) for g in range(k)]
 D,F,H,R1=get(m,bodies[0],(2,)*k,tables)
 assert (R1.starts,R1.runs,R1.n)==shape and H[-1][1]==q+1
 r0=S.selected_sources(A,Q,C,idx,pre_nodes[0],q,D,R0,x)
 b,eq,cl,j,ci,u,v=r0
 g=x[0]^x[1];r=2*x[1]+x[2];a=S.sign_address(A,D,g,r)
 assert D.bit(A,a)==F[a]==b
 assert physical_bit(H,F,j)==eq
 clk=Q.pack_clock(len(F),len(H)-1,14)
 assert clk[ci]==cl
 raw+=1;trace+=1;clock+=1
 if b:
  assert eq==int(x[0]==(1^x[2]) and x[1]==x[3])
 # Actual branch-0 baseline b=1, eq=0, cl=1. One mismatch witness
 # x0 != (1 xor x2) plus raw sign is sufficient, not full false fiber.
 if b==1 and eq==0:
  full.append(x)
 if x[0]==x[3] and x[0]==x[2]:
  reduced.append(x)
  assert (b,eq,cl)==(1,0,1)
 seen[x]=(b,eq,cl)
 if x==(0,0,0,0):
  # Complete real native packet rather than just sampled row.
  z=Q.build(E,F,H,14)
  assert z.trace[j]==eq and z.clock[ci]==cl
  assert Q.check_q(E,Q.mark(F),Q.mark([1]*14),Q.mark(()),z,(q,rows));checks+=1
assert len(reduced)==4 and set(reduced)<set(full) and any(any(y) for y in reduced)
# Arbitrary table-address function on a chosen list can implement OR of
# address bits. Here actual two-bit gate/row lookup suffices: no cheap
# observation-count bound even though metadata unchanged and only one read.
# Use 2 gates, 4 rows, choose g=high bit and row low two bits.
bad=[]
for n0 in range(8):
 x=tuple((n0>>j)&1 for j in range(3))
 D=C.Raw(m,bodies[0],Desc([(2,(2,))]),[(1,0,0,0),(0,0,0,0)])
 F=A.alias(m,bodies[0],D.tables,(2,2));assert A.decode(F) is not None
 g=x[2];r=x[0]+2*x[1];a=S.sign_address(A,D,g,r)
 assert D.bit(A,a)==F[a]==int(any(x));bad.append(F[a])
assert bad==[0]+[1]*7
print('address-normal exact states',q,'router first run',R0.starts[1],R0.runs[0],'native aliases',len(seen),'genuine Q',checks,'actual raw/trace/clock',raw,trace,clock,'baseline full fiber',len(full),'one mismatch affine fiber',len(reduced),'isolated OR lookup',bad,flush=True)
