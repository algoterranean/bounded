from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3121_C3128/R3121'))
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q,wide_alias as A
from frontier import DAG,check
N=Q.N;A.setup(N);P=A.P
# A real projected core is width m, body tautologically satisfiable given
# x_(m-1)=1, but its signs encode a source's observed core information.
h=4;m=6
G=DAG(h+1) # last input actual earlier terminal sign, frozen during selection
p=G.add(0,1);p=G.add(p,2);p=G.add(p,3)
p2=G.add(p,4)
# All six pairwise ANDs genuinely enter unused truth rows of a proof suffix.
payload=[G.mul(i,j) for i in range(h) for j in range(i+1,h)]
# Additional arbitrary nonlinear terms cannot affect canonical body signs.
payload += [G.mul(payload[0],payload[-1]), G.mul(4,payload[2])]
s,r,live,fiber=check(G,[p,p2],list(range(h)),{4:0})
sp,rp,lp,fp=check(G,[p,p2]+payload,list(range(h)),{4:0})
assert (s,r,len(fiber))==(0,1,8) and sp>=h and r+ s<h
print('explicit extracted-source DAG projection',s,r,'full physical payload nonlinear',sp,'full affine rank',rp,'canonical fiber',len(fiber),'live core gates',live,flush=True)
# Sharp opposite source: all h active bits copied into actual retained clause signs.
s0,r0,_,fiber0=check(G,list(range(h)),list(range(h)),{4:0})
assert (s0,r0,len(fiber0))==(0,h,1)
# Construct actual arbitrary-width raw grammar with proof suffix preserving units.
def body(v):
 return [[(i,bool(b)),(m-1,True)] for i,b in enumerate(v)]
def source(x,prev=0):
 v=G.eval(tuple(x)+(prev,),[p,p2]+payload);b=body(v[:2]);vv=v[2:]
 # first constant1, two following gates forced0/1 by earlier unit; nonlinear
 # bits enter only truth rows whose previous y disagrees with proved value.
 t0=(1,1,1,1);t1=(vv[0],0,vv[1],0);t2=(1,vv[2],1,vv[3])
 ts=[t0,t1,t2]+[tuple(vv[i:i+4]) for i in ()]
 # unclaimed table can carry four remaining nonlinear bits
 ts.append(tuple(vv[4:8]));cs=[1,0,1,P.NONE]
 return A.alias(m,b,ts,cs),A.keycore(m,b)
# Native all assignments key fiber and actual Val, arbitrary width.
ss,idx=A.states();handoff=len(ss);q=handoff+1
default=N.Row(q+1,(0,)*5+(1,)*6);rows=[default]*(q*N.SCAN_D)
A.put_native(N,rows,q,ss,idx,handoff)
def prep(F):
 M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 while M.s!=handoff:
  assert M.s<q;M.step();assert M.t<30*(len(F)+20)
 assert M.h==len(F)+1 and M.head[0]==1 and all(M.tapes[t].get(M.head[t],0)==0 for t in (1,2))
 i=1;v=[]
 while M.tapes[0].get(i,0):v.append(M.tapes[0][i]-1);i+=1
 assert tuple(v)==A.key(F)
 return M.t
key0=None;keys=set();raws=set();count=0;vt=0;mx=0
for x in product((0,1),repeat=h):
 for prev in (0,1):
  F,K=source(x,prev);assert A.decode(F) is not None
  mx=max(mx,prep(F));count+=1
  assert A.key(F)==(1,)+K
  for a in ((0,)*m,(0,)*(m-1)+(1,),(1,)*m):
   w=A.lift(F,a);assert A.project(F,w)==a and N.raw_verify(F,w)==N.raw_verify(K,a);vt+=1
  if prev==0:
   if x==(0,)*h:key0=K
   assert (K==key0)==(x in fiber)
   raws.add(F)
 # Sharp full rank retained body: actual canonical normalization keeps every bit.
 F=A.alias(m,body(x),[(1,1,1,1)],[1]);mx=max(mx,prep(F));count+=1
 keys.add(A.key(F));w=A.lift(F,(0,)*(m-1)+(1,));assert N.raw_verify(F,w);vt+=1
assert len(keys)==2**h
print('actual native source packed-core checks',count,'Val',vt,'distinct payload raws',len(raws),'injective retained keys',len(keys),'max physical prep',mx,flush=True)
# Real native two round replay on a selected actual END switch group.
# First query and second canonical key fixed through a nonzero parity repair;
# second has genuine invalid provisional NO. Raw depends literal code switch
# bits and prior physical terminal sign. Use a compact suffix to keep Q feasible.
B=Path(__file__).resolve().parents[2]
# Build actual exact canonical key route from preprocessor handoff.
def smallsource(x,prev):
 v=G.eval(tuple(x)+(prev,),[p,p2]+payload)
 # Previous sign permitted in payload; core must not change before repair
 # prefix's first occurrence, and after first YES use only invariant p.
 F=A.alias(m,body((v[0],v[0])),[(1,1,1,1),(v[2],0,v[3],0)],[1,0])
 return F
F0=smallsource((0,)*h,0);K=A.key(F0)
nxt=len(ss)
def fresh():
 global nxt
 s=nxt;nxt+=1;return s
nodes=[fresh() for _ in range(len(K)+1)];ends=[];z=nodes[-1]
for i in range(h):
 if nxt%2:fresh()
 u,v=fresh(),fresh();ends.append((z,u,v));z=u
q=nxt+1;default=N.Row(q+1,(0,)*5+(1,)*6);rows=[default]*(q*N.SCAN_D)
A.put_native(N,rows,q,ss,idx,nodes[0])
def ri(s,b):return N.scan_index(s,3,(b,0,0,0,0))
def put(s,b,d,advance=False):rows[ri(s,b)]=N.Row(d,(b,0,0,0,0)+(1,2 if advance else 1,1,1,1,1))
for i,b in enumerate(K):put(nodes[i],b+1,nodes[i+1],True)
for s,u,v in ends:put(s,0,u);put(v,0,q)
def rowbits(r):return bytes(N.bits(r.dest,N.width(q)))+bytes(z for a in r.actions for z in N.bits(a,2))
rl=N.width(q)+22;E=bytearray(b'\x01'*q+b'\x00'+rowbits(default)*(q*N.SCAN_D)+b'\x01')
for i,r in enumerate(rows):
 if r!=default:E[q+1+i*rl:q+1+(i+1)*rl]=rowbits(r)
positions=[q+1+ri(s,0)*rl+N.width(q)-1 for s,u,v in ends]
memo=(0,)*(m-1)+(1,)
def replay():
 Z=[];Fs=[];ok=[];signs=[]
 for i in range(2):
  x=tuple(E[p] for p in positions)
  F=smallsource(x,int(Z[-1].yes) if Z else 0);assert A.key(F)==K
  w=() if i==0 else A.lift(F,memo)
  M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);H=[Q.snap(M)]
  while M.s<q:M.step();H.append(Q.snap(M));assert M.t<30*(len(F)+20)+q
  yes=M.s==q;z=Q.build(E,F,H,16,A.lift(F,memo) if yes else None)
  v=Q.check_q(E,Q.mark(F),Q.mark([1]*16),Q.mark(w),z,(q,rows))
  assert v==(yes or not N.raw_verify(F,w));Z.append(z);Fs.append(F);ok.append(v);signs.append(int(yes))
 return Fs,Z,ok,signs
r0=replay();assert r0[2]==[True,False]
# Parity-preserving nonzero update, x0=x1=1, changes real proof payload AND.
for i in (0,1):
 E[positions[i]]=1;s,u,v=ends[i];put(s,0,v)
r1=replay();assert all(r1[2]) and r1[3]==[1,1] and r0[0][0]!=r1[0][0]
print('actual source Q checks',4,'physical states',q,'dense bits',len(E),'signs',r0[3],r1[3],'raw changed',r0[0][0]!=r1[0][0],'trace changed',r0[1][0].trace!=r1[1][0].trace,flush=True)
