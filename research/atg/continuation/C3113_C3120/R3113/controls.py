from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q, proof_chain as A
N=Q.N;A.setup(N);C=A.C
ss,idx=A.states();key=(1,)+C.CORE[1];nxt=len(ss)
def fresh():
 global nxt
 s=nxt;nxt+=1;return s
# One exact key branch with a three-switch terminal chain.
nodes=[fresh() for _ in range(len(key)+1)]
ends=[];s=nodes[-1]
for _ in range(3):
 if nxt%2:fresh()
 u,v=fresh(),fresh();ends.append((s,u,v));s=u
q=nxt+1
default=N.Row(q+1,(0,)*5+(1,)*6);rows=[default]*(q*N.SCAN_D)
A.put_native(N,rows,q,ss,idx,nodes[0])
def ri(s,b):return N.scan_index(s,3,(b,0,0,0,0))
def put(s,b,d,advance=False):
 rows[ri(s,b)]=N.Row(d,(b,0,0,0,0)+(1,2 if advance else 1,1,1,1,1))
for i,b in enumerate(key):put(nodes[i],b+1,nodes[i+1],True)
for s,u,v in ends:put(s,0,u);put(v,0,q)
# Actual dense physical word; fast repeated default row initialization avoids
# Python tuple of >100M boxed bits. Every override serialized in exact grammar.
def rowbits(r):return bytes(N.bits(r.dest,N.width(q)))+bytes(z for a in r.actions for z in N.bits(a,2))
Rlen=N.width(q)+22
E=bytearray(b'\x01'*q+b'\x00'+rowbits(default)*(q*N.SCAN_D)+b'\x01')
for i,r in enumerate(rows):
 if r!=default:E[q+1+i*Rlen:q+1+(i+1)*Rlen]=rowbits(r)
# Whole dense witness physical coverage (all repeated default rows too).
cache={}
for i,r in enumerate(rows):
 if r not in cache:cache[r]=rowbits(r)
 assert E[q+1+i*Rlen:q+1+(i+1)*Rlen]==cache[r]
assert E.index(0)==q and E[-1]==1
print('actual dense native code states',q,'physical bits',len(E),'all rows serialized',len(rows),flush=True)
def mk(F):return N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
def prep(F):
 M=mk(F)
 while M.s!=nodes[0]:
  assert M.s<q,(M.s,M.t,len(F));M.step();assert M.t<20*(len(F)+20)
 assert M.h==len(F)+1 and M.head[0]==1 and M.tapes[1].get(M.head[1],0)==0
 i=1;v=[]
 while M.tapes[0].get(i,0):v.append(M.tapes[0][i]-1);i+=1
 assert tuple(v)==A.key(F)
 d=A.decode(F)
 if d is not None:assert len(F)==A.raw_length(d[2]) and M.t==A.elapsed(d[2]),(len(F),d[2],M.t,A.elapsed(d[2]))
 return M.t
checks=accept=reject=valuation=0;mx=0
for n in range(7):
 for F in product(range(2),repeat=n):
  mx=max(mx,prep(F));checks+=1;reject+=1
for b in range(2):
 for t in product(range(2),repeat=4):
  for c in (0,1,A.NONE):
   F=A.alias(b,[t],[c]);mx=max(mx,prep(F));checks+=1
   d=A.decode(F)
   assert (d is not None)==A.checktable(b,A.INITIAL,c,t)
   if d is None:reject+=1;continue
   accept+=1
   for a in product(range(2),repeat=2):
    w=A.lift(F,a);assert A.project(F,w)==a
    assert N.raw_verify(F,w)==(N.raw_verify(C.CORE[b],a) and (c==A.NONE or w[-1]==c)) or not N.raw_verify(C.CORE[b],a)
    assert N.raw_verify(F,w)==N.raw_verify(C.CORE[b],a);valuation+=1
   for i in (len(C.CORE[b]),len(F)-1):
    bad=list(F);bad[i]^=1;mx=max(mx,prep(bad));checks+=1
    assert A.decode(bad) is None;reject+=1
# Genuine chain using a previous proven 1: first proves 1 under (x0=1 or y=0),
# second gate depends on y and proves 0 with y=1. Third unproved arbitrary.
for b in range(2):
 for n in range(1,5):
  t0=tuple(int(A.allowed(b,A.INITIAL,x,y)) for x,y in product(range(2),repeat=2))
  ts=[t0]+[(1,0,1,0) if i%2 else (0,1,0,1) for i in range(1,n)]
  cs=[1]+[0 if i%2 else 0 for i in range(1,n)]
  # use alternating negation: previous bit determines next, and nonconstant on other y.
  ts=[t0]+[(1,0,1,0)]*(n-1);cs=[1]+[i%2==0 for i in range(1,n)];cs=list(map(int,cs))
  F=A.alias(b,ts,cs);assert A.decode(F) is not None;mx=max(mx,prep(F));checks+=1;accept+=1
  for w in product(range(2),repeat=2+n):
   if N.raw_verify(F,w):assert N.raw_verify(C.CORE[b],A.project(F,w));valuation+=1
  for a in product(range(2),repeat=2):
   assert N.raw_verify(F,A.lift(F,a))==N.raw_verify(C.CORE[b],a);valuation+=1
  if n>=2:
   bad=A.alias(b,ts,cs[:-1]+[1-cs[-1]])
   assert A.decode(bad) is None;mx=max(mx,prep(bad));checks+=1;reject+=1
print('native proof grammar checks',checks,'accepted',accept,'rejected',reject,'actual Val tests',valuation,'max elapsed',mx,flush=True)
# Actual full candidate replay, first query has no submitted witness, second
# uses valid full chain witness and gate depends on prior actual elapsed.
t0=(1,0,1,1);memo={}
def replay(active):
 Z=[];Fs=[];passes=[];signs=[]
 for i in range(2):
  ts=[] if i==0 and not active else [t0 if i==0 or Z[0].t%2 else (1,1,1,1)]
  cs=[1]*len(ts)
  F=A.alias(1,ts,cs);assert A.decode(F) is not None
  w=() if i==0 else A.lift(F,(1,0))
  M=mk(F);H=[Q.snap(M)]
  while M.s<q:
   M.step();H.append(Q.snap(M));assert M.t<20*(len(F)+20)+q
  sign=M.s==q;z=Q.build(E,F,H,16,A.lift(F,memo[key]) if sign else None)
  ok=Q.check_q(E,Q.mark(F),Q.mark([1]*16),Q.mark(w),z,(q,rows))
  assert ok==(sign or not N.raw_verify(F,w))
  assert A.key(F)==key
  Z.append(z);Fs.append(F);passes.append(ok);signs.append(int(sign))
 return Fs,Z,passes,signs
r0=replay(False);assert r0[2]==[True,False]
memo[key]=(1,0);s,u,v=ends[0];put(s,0,v)
pos=q+1+ri(s,0)*Rlen+N.width(q)-1
assert E[pos]==0;E[pos]=1;assert E[q+1+ri(s,0)*Rlen:q+1+(ri(s,0)+1)*Rlen]==rowbits(rows[ri(s,0)])
r1=replay(True);assert all(r1[2]) and r1[3]==[1,1] and r0[0][0]!=r1[0][0]
print('4 actual Q replay signs',r0[3],r1[3],'raw lengths',[len(F) for F in r0[0]+r1[0]],'elapsed',[z.t for z in r0[1]+r1[1]],'original records regenerated',flush=True)
