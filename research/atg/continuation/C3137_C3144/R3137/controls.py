from pathlib import Path
from itertools import product
import sys,random
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C3121_C3128/R3121'));sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q,wide_alias as A
from path_cert import *
N=Q.N;A.setup(N);P=A.P
h=4;m=4
# The second observation is adaptive: after parity0, read product x2*x3;
# after parity1, a different predicate (not needed to preserve zero path).
T=Node(X(Var(0),Var(1)),Node(M(Var(2),Var(3)),Leaf('base'),Leaf('off')),
       Node(M(Var(0),Var(2)),Leaf('off'),Leaf('off')))
D,fs,cert=fiber(T,h);assert D==3 and len(fs)==6
assert (1,1,0,0) in fs
badpath,tag=cert
assert not verify(T,([(frozenset(),0)]+badpath[1:],tag),h)
assert not verify(T,(badpath[:-1],tag),h)
# Sharp isolated zero fiber: one binary predicate, but degree h.
p=Const(1)
for i in range(h):p=M(p,X(Const(1),Var(i)))
OR=X(Const(1),p);isol=Node(OR,Leaf('base'),Leaf('off'))
d0,f0,c0=fiber(isol,h);assert (d0,len(f0))==(h,1)
print('path certificate h',h,'degrees',[deg(z) for z,_ in cert[0]],'fiber',len(fs),'isolated OR degree/fiber',d0,len(f0))
# Actual arbitrary-width physical raw writer. All cores SAT by x_(m-1)=1.
# Offpath body exposes actual complete switch vector, zero path fixed 2 clauses.
def body(vals):return [[(i,bool(b)),(m-1,True)] for i,b in enumerate(vals)]
def source(x,prev=0):
 # We deliberately allow repeated variables in body when i=m-1: still
 # a valid exact raw. Width m fixed, even off path.
 vals=(0,0) if run(T,x)=='base' else tuple(x)
 F=A.alias(m,body(vals),[(1,1,1,1),(x[0]&x[1],0,(x[2]&x[3])^prev,0)],[1,0])
 return F
ss,idx=A.states();handoff=len(ss);q=handoff+1
default=N.Row(q+1,(0,)*5+(1,)*6);rows=[default]*(q*N.SCAN_D);A.put_native(N,rows,q,ss,idx,handoff)
def prep(F):
 M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 while M.s!=handoff:assert M.s<q;M.step();assert M.t<30*(len(F)+20)
 i=1;v=[]
 while M.tapes[0].get(i,0):v.append(M.tapes[0][i]-1);i+=1
 assert tuple(v)==A.key(F);assert M.h==len(F)+1
 return M.t
base=A.key(source((0,)*h));keys=[];raws=set();n=0;vt=0;mx=0
for x in product((0,1),repeat=h):
 for prev in (0,1):
  F=source(x,prev);assert A.decode(F) is not None
  mx=max(mx,prep(F));n+=1
  k=A.key(F);assert (k==base)==(x in fs)
  w=A.lift(F,(0,)*(m-1)+(1,));assert N.raw_verify(F,w) and A.project(F,w)==(0,)*(m-1)+(1,);vt+=1
  if prev==0:keys.append(k);raws.add(F)
# Exact padded key output truth-table rank after subtracting baseline.
L=max(map(len,keys));col=[tuple(k+(0,)*(L-len(k)))+(int(len(k)>len(base)),) for k in keys]
Mtx=[[a^b for a,b in zip(row,col[0])]for row in col];rank=0
for j in range(L+1):
 p=next((i for i in range(rank,len(Mtx)) if Mtx[i][j]),None)
 if p is None:continue
 Mtx[rank],Mtx[p]=Mtx[p],Mtx[rank]
 for i in range(rank+1,len(Mtx)):
  if Mtx[i][j]:Mtx[i]=[a^b for a,b in zip(Mtx[i],Mtx[rank])]
 rank+=1
assert rank>=h
print('actual native path source',n,'prep',vt,'Val','distinct raw',len(raws),'exact full padded output rank',rank,'max prep',mx,flush=True)
# Genuine historical code and two-round source replay; parity-preserving repair
# selects nonzero x0=x1=1 at selected END block; truth payload/elapsed can change.
nxt=len(ss)
def fresh():
 global nxt
 s=nxt;nxt+=1;return s
nodes=[fresh()for _ in range(len(base)+1)];ends=[];z=nodes[-1]
for _ in range(h):
 if nxt%2:fresh()
 u,v=fresh(),fresh();ends.append((z,u,v));z=u
q=nxt+1;default=N.Row(q+1,(0,)*5+(1,)*6);rows=[default]*(q*N.SCAN_D);A.put_native(N,rows,q,ss,idx,nodes[0])
def ri(s,b):return N.scan_index(s,3,(b,0,0,0,0))
def put(s,b,d,advance=False):rows[ri(s,b)]=N.Row(d,(b,0,0,0,0)+(1,2 if advance else 1,1,1,1,1))
for i,b in enumerate(base):put(nodes[i],b+1,nodes[i+1],True)
for s,u,v in ends:put(s,0,u);put(v,0,q)
def rowbits(r):return bytes(N.bits(r.dest,N.width(q)))+bytes(z for a in r.actions for z in N.bits(a,2))
rl=N.width(q)+22;E=bytearray(b'\x01'*q+b'\x00'+rowbits(default)*(q*N.SCAN_D)+b'\x01')
for i,r in enumerate(rows):
 if r!=default:E[q+1+i*rl:q+1+(i+1)*rl]=rowbits(r)
pos=[q+1+ri(s,0)*rl+N.width(q)-1 for s,u,v in ends];memo=(0,)*(m-1)+(1,)
def replay():
 Z=[];Fs=[];ok=[];signs=[]
 for i in range(2):
  x=tuple(E[p]for p in pos);assert matches(cert[0],x)
  F=source(x,int(Z[-1].yes)if Z else 0);assert A.key(F)==base
  w=() if i==0 else A.lift(F,memo)
  M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);H=[Q.snap(M)]
  while M.s<q:M.step();H.append(Q.snap(M));assert M.t<30*(len(F)+20)+q
  yes=M.s==q;z=Q.build(E,F,H,16,A.lift(F,memo)if yes else None)
  v=Q.check_q(E,Q.mark(F),Q.mark([1]*16),Q.mark(w),z,(q,rows))
  assert v==(yes or not N.raw_verify(F,w));Z.append(z);Fs.append(F);ok.append(v);signs.append(int(yes))
 return Fs,Z,ok,signs
r0=replay();assert r0[2]==[True,False]
for i in (0,1):
 E[pos[i]]=1;s,u,v=ends[i];put(s,0,v)
 assert E[q+1+ri(s,0)*rl:q+1+(ri(s,0)+1)*rl]==rowbits(rows[ri(s,0)])
r1=replay();assert all(r1[2])and r1[3]==[1,1]and r0[0][0]!=r1[0][0]
print('actual adaptive path Q checks4 states',q,'dense bits',len(E),'signs',r0[3],r1[3],'raw changed',r0[0][0]!=r1[0][0],'trace changed',r0[1][0].trace!=r1[1][0].trace,flush=True)
# Random path checks, degree-bound support measured; not used to prove parity.
rng=random.Random(3137);checks=0;valid=0
for h0 in range(1,7):
 for _ in range(30):
  def expr(d):
   if d==0:return Var(rng.randrange(h0))
   return (X if rng.randrange(2) else M)(expr(d-1),expr(d-1))
  T0=Node(expr(1),Node(expr(2),Leaf('a'),Leaf('b')),Node(expr(1),Leaf('c'),Leaf('d')))
  dd,ff,cc=fiber(T0,h0);checks+=1
  assert verify(T0,cc,h0)
  if dd<h0:assert len(ff)%2==0 and len(ff)>=2**(h0-dd);valid+=1
print('random exact path certificates',checks,'nonzero even/support bound controls',valid)
