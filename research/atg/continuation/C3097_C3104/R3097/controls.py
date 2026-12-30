"""Actual native semantic alias stripping and full regenerated replay.
Prior canonical keys preserved while literal raw queries and true histories change."""
from pathlib import Path
from itertools import product
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2001_C2008/G2004'),str(R/'C2537_C2544/R2537')]
import packed_q as Q
import native_prefix as P
import alias
N=Q.N;alias.setup(N,P)
A=tuple(N.encode_formula([[(0,True)]]));B0=tuple(N.encode_formula([[(0,False)]]))
dif=[i for i,(a,b) in enumerate(zip(A,B0)) if a!=b]
assert len(dif)==1 and len(A)==len(B0)
j=dif[0];pre=A[:j];suf=A[j+1:];B=2;h=4
states,idx=alias.states()
nxt=len(states)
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
ends=[chain(('e',j),h) for j in range(B)]
q=nxt+1
rows=[N.Row(q+1,(0,)*5+(1,)*6)]*(q*N.SCAN_D)
alias.put_native(N,rows,q,states,idx,pre_nodes[0])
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
pos={g:tuple(q+1+row_index(s,g[1]+1 if g[0]=='r' else 0)*(N.width(q)+22)+N.width(q)-1 for s,u,v in ls)
     for g,ls in groups.items()}
E=bytearray(N.serialize(rows,q,5))
assert all(not E[i] for pp in pos.values() for i in pp)
def mk(F):return N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
def actual_core(F):
 M=mk(F)
 while M.s!=pre_nodes[0]:
  assert M.s<q;M.step();assert M.t<10*(len(F)+len(alias.H0)+1)
 assert M.h==len(F)+1 and M.head[0]==1
 C=[];i=1
 while M.tapes[0].get(i,0):
  C.append(M.tapes[0][i]-1);i+=1
 assert tuple(C)==alias.key(F)[0]
 return M.t
checks=0;transport=0;maxpre=0
for n in range(7):
 for F in product((0,1),repeat=n):
  maxpre=max(maxpre,actual_core(F));checks+=1
# Exact valid, invalid, empty and width-effect cores; arbitrary orientation headers.
cores=[A,B0,(),N.encode_formula([[]]),N.encode_formula([[(3,True)]]),(0,1,1),(1,),alias.H0+(1,)]
for core in cores:
 for n in range(4):
  for hs in product((0,1),repeat=n):
   F=alias.alias(core,hs);c,k=alias.key(F)
   maxpre=max(maxpre,actual_core(F));checks+=1
   wo=alias.width(F);wc=alias.width(c)
   assert (wo is None)==(wc is None)
   if wo is None:continue
   assert wo==max(wc,int(k>0))
   for w in product((0,1),repeat=wo):
    assert N.raw_verify(F,w)==N.raw_verify(c,w[:wc]);transport+=1
    if N.raw_verify(F,w):assert N.raw_verify(F,alias.lift(F,alias.project(F,w)))
print('actual native semantic-strip states',len(states),'raw→canonical checks',checks,
      'literal Val projection/lift checks',transport,'max prep elapsed',maxpre,'header bits',len(alias.H0))
# Actual W terms intentionally change raw alias syntax after each candidate switch update.
# Complete full replay even after Q-invalid NO, using genuine actual records.
memo={}
def activation_count():
 return sum(any(E[p] for p in ps) for ps in pos.values())
def headers(n,k):return tuple((j+k)%2 for j in range(n))
def teacher(i,Z):
 if i==0:
  return alias.alias(A,headers(1+activation_count(),activation_count())),()
 if i==1:
  return alias.alias(A,headers(1+Z[0].t%3,Z[0].n)),(1,)
 return alias.alias(B0,headers(1+(Z[0].t+Z[1].t)%3,Z[1].n)),(0,)
def replay():
 Z=[];Fs=[];Ws=[];keys=[];signs=[];passes=[]
 for i in range(3):
  F,w=teacher(i,Z);c,_=alias.key(F);M=mk(F);H=[Q.snap(M)]
  while M.s<q:
   M.step();H.append(Q.snap(M));assert M.t<=10*(len(F)+len(alias.H0)+1)+q
  sign=M.s==q;d=12
  cw=alias.lift(F,memo[c]) if sign else None
  z=Q.build(E,F,H,d,cw)
  ok=Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(w),z,(q,rows))
  assert ok==(sign or not N.raw_verify(F,w))
  Z.append(z);Fs.append(F);Ws.append(w);keys.append(c);signs.append(int(sign));passes.append(ok)
 return keys,signs,passes,Fs,Ws,Z
def update(g,j):
 # Set one nonzero switch in a predetermined target block. Complete canonical
 # output vector here is exactly (A,A,B0), independent of all switch bits.
 # Raw query W1 depends on code activation, hence not preserved.
 assert not any(E[p] for p in pos[g])
 i=j*h;E[pos[g][i]]=1;s,u,v=groups[g][i];put(s,g[1]+1 if g[0]=='r' else 0,v)
keys0,signs0,ok0,Fs0,Ws0,Z0=replay()
assert keys0==[A,A,B0] and signs0==[0,0,0] and ok0==[True,False,False]
update(('r',A[j]),1);r1=replay()
assert r1[0]==keys0 and r1[3][0]!=Fs0[0] and r1[5][0]!=Z0[0]
update(('r',B0[j]),0);r2=replay()
assert r2[0]==keys0 and r2[3][0]!=r1[3][0] and r2[5][0]!=r1[5][0]
assert r2[1]==[0,0,0] and r2[2]==[True,False,False]
# First failing valid raw NO is second query, canonical A first occurred round1.
memo[A]=alias.project(r2[3][1],r2[4][1]);update(('e',1),0);r3=replay()
assert r3[0]==keys0 and r3[1]==[1,1,0] and r3[2]==[True,True,False]
assert r3[3][0]!=r2[3][0] and r3[5][0]!=r2[5][0]
memo[B0]=alias.project(r3[3][2],r3[4][2]);update(('e',0),0);r4=replay()
assert r4[0]==keys0 and r4[1]==[1,1,1] and all(r4[2])
assert r4[3][0]!=r3[3][0] and r4[5][0]!=r3[5][0]
assert E==bytearray(N.serialize(rows,q,5)) and N.parse(E,5)==(q,tuple(rows))
print('actual composed alias replay states',q,'native Q checks',15,
      'canonical sequence invariant',keys0==r4[0],'actual sign growth',signs0,r3[1],r4[1])
print('first raw lengths',*[len(x[3][0]) for x in (r1,r2,r3,r4)],
      'first real elapsed',*[x[5][0].t for x in (r1,r2,r3,r4)],
      'final original Q checks all pass; earlier actual raw/history deliberately changed')
