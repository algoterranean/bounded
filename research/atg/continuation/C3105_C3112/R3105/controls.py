from pathlib import Path
from itertools import product
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
import chain_alias as A
N=Q.N;A.setup(N)
core=[(1,)+c for c in A.CORE]
dif=[i for i,(a,b) in enumerate(zip(*core)) if a!=b]
assert len(dif)==1
j=dif[0];pre=core[0][:j];suf=core[0][j+1:]
states,idx=A.states();nxt=len(states);h=3;B=2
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
 groups[key]=ls
 return start
roots=[chain(('r',b),B*h) for b in (0,1)]
ends=[chain(('e',i),h) for i in range(B)]
q=nxt+1
rows=[N.Row(q+1,(0,)*5+(1,)*6)]*(q*N.SCAN_D)
A.put_native(N,rows,q,states,idx,pre_nodes[0])
def row_index(s,b):return N.scan_index(s,3,(b,0,0,0,0))
def put(s,b,d,advance=False):
 rows[row_index(s,b)]=N.Row(d,(b,0,0,0,0)+(1,2 if advance else 1,1,1,1,1))
def scan(nodes,seq):
 for i,b in enumerate(seq):put(nodes[i],b+1,nodes[i+1],True)
scan(pre_nodes,pre)
for b in (0,1):
 put(pre_nodes[-1],b+1,roots[b])
 for i,(s,u,v) in enumerate(groups['r',b]):
  put(s,b+1,u);put(v,b+1,suf_nodes[i//h][0],True)
for i,ns in enumerate(suf_nodes):
 scan(ns,suf);put(ns[-1],0,ends[i])
 for s,u,v in groups['e',i]:
  put(s,0,u);put(v,0,q)
# Fallback paths need no YES.
pos={g:tuple(q+1+row_index(s,g[1]+1 if g[0]=='r' else 0)*(N.width(q)+22)+N.width(q)-1 for s,u,v in ls)
     for g,ls in groups.items()}
E=bytearray(N.serialize(rows,q,5));assert all(not E[i] for pp in pos.values() for i in pp)
def mk(F):return N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
def prep(F):
 M=mk(F)
 while M.s!=pre_nodes[0]:
  assert M.s<q,(F,M.s,M.t,M.head,M.h)
  M.step();assert M.t<20*(len(F)+20),(len(F),M.t,M.s,M.head,M.h)
 assert M.h==len(F)+1 and M.head[0]==1 and M.tapes[1].get(M.head[1],0)==0
 C=[];i=1
 while M.tapes[0].get(i,0):
  C.append(M.tapes[0][i]-1);i+=1
 assert tuple(C)==A.key(F),(F,C,A.key(F))
 d=A.decode(F)
 if d is not None:
  k=len(d[1]);assert len(F)==A.raw_length(k) and M.t==A.elapsed(k)
 return M.t
rng=random.Random(3105);checks=0;trans=0;mx=0
for n in range(8):
 for F in product((0,1),repeat=n):
  mx=max(mx,prep(F));checks+=1
for b in (0,1):
 for tab in product((0,1),repeat=4):
  F=A.alias(b,[tab]);mx=max(mx,prep(F));checks+=1
  for a in product((0,1),repeat=2):
   w=A.lift(F,a);assert A.project(F,w)==a
   assert N.raw_verify(F,w)==N.raw_verify(A.CORE[b],a);trans+=1
  for j0 in (0,len(A.CORE[b]),len(F)-1,len(F)//2):
   G=list(F);G[j0]^=1;mx=max(mx,prep(G));checks+=1
 for n in range(2,7):
  F=A.alias(b,[tuple(rng.randrange(2) for _ in range(4)) for _ in range(n)])
  mx=max(mx,prep(F));checks+=1
  for a in product((0,1),repeat=2):
   w=A.lift(F,a);assert A.project(F,w)==a and N.raw_verify(F,w)==N.raw_verify(A.CORE[b],a);trans+=1
  for G in (F[:-1],F+(0,),F+tuple(A.gate(2,(0,0,0,0)))):
   mx=max(mx,prep(G));checks+=1
for b in (0,1):
 for t in product((0,1),repeat=4):
  F=A.alias(b,[t,t])
  for w in product((0,1),repeat=4):
   if N.raw_verify(F,w):
    assert N.raw_verify(A.CORE[b],A.project(F,w));trans+=1
print('actual functional chain prep states',len(states),'checks',checks,'witness tests',trans,'max elapsed',mx,flush=True)
# Real KPT replay: same canonical key, teacher changes truth function with code
# activation and real prior elapsed. One gate suffix or none to limit old Q.
memo={}
def activation_count():return sum(any(E[p] for p in pp) for pp in pos.values())
def tables(k):return [tuple((k>>i)&1 for i in range(4))]
def teacher(i,Z):
 if i==0:return A.alias(0,[] if activation_count()%2==0 else tables(activation_count())),()
 if i==1:
  F=A.alias(0,tables(Z[0].t%16));return F,A.lift(F,(0,0))
 F=A.alias(1,[] if Z[1].yes else tables(Z[1].t%16));return F,A.lift(F,(1,0))
def replay():
 Z=[];signs=[];Fs=[];Ws=[];passes=[]
 for i in range(3):
  F,w=teacher(i,Z);k=A.key(F);M=mk(F);H=[Q.snap(M)]
  while M.s<q:
   M.step();H.append(Q.snap(M));assert M.t<20*(len(F)+20)+q
  sign=M.s==q
  z=Q.build(E,F,H,12,A.lift(F,memo[k]) if sign else None)
  ok=Q.check_q(E,Q.mark(F),Q.mark([1]*12),Q.mark(w),z,(q,rows))
  assert ok==(sign or not N.raw_verify(F,w))
  Z.append(z);Fs.append(F);Ws.append(w);signs.append(int(sign));passes.append(ok)
 return [A.key(F) for F in Fs],signs,passes,Fs,Ws,Z
def update(g,target):
 i=target*h
 assert not any(E[p] for p in pos[g]);E[pos[g][i]]=1
 s,u,v=groups[g][i];put(s,g[1]+1 if g[0]=='r' else 0,v)
r0=replay();assert r0[1]==[0,0,0] and r0[2]==[True,False,False]
update(('r',core[0][j]),1);r1=replay()
update(('r',core[1][j]),0);r2=replay()
memo[core[0]]=A.project(r2[3][1],r2[4][1]);update(('e',1),0);r3=replay()
assert r3[1]==[1,1,0] and r3[2]==[True,True,False]
memo[core[1]]=A.project(r3[3][2],r3[4][2]);update(('e',0),0);r4=replay()
assert r4[1]==[1,1,1] and all(r4[2])
assert all(x[0]==r0[0] for x in (r1,r2,r3,r4))
assert r0[3][0]!=r1[3][0] and r0[5][0]!=r1[5][0]
assert N.parse(E,5)==(q,tuple(rows)) and E==bytearray(N.serialize(rows,q,5))
print('native Q checks 15 states',q,'signs',r0[1],r3[1],r4[1],'canonical keys invariant')
print('real first raw lengths',[len(x[3][0]) for x in (r0,r1,r2,r3,r4)],'elapsed',[x[5][0].t for x in (r0,r1,r2,r3,r4)],'physical Q changed',r0[5][0]!=r4[5][0])
