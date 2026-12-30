"""Actual native compact-preprocessing + repeated-target router handoff.
Full original raw F, native elapsed/input/work records and Val retained."""
from pathlib import Path
from itertools import product
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
import codec
N=Q.N
F0=N.encode_formula([[(15,True)]])
F1=N.encode_formula([[(15,False)]])
C0=codec.enc(F0);C1=codec.enc(F1)
assert codec.dec(C0)==F0 and codec.dec(C1)==F1
dif=[i for i,(x,y) in enumerate(zip(C0,C1)) if x!=y]
assert len(C0)==len(C1) and len(dif)==1
j=dif[0];pre=C0[:j];suf=C0[j+1:];B=2;h=4
states,idx=codec.compile_states()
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
zero=(0,)*5
rows=[N.Row(q+1,(0,)*5+(1,)*6)]*(q*N.SCAN_D)
codec.put_native(N,rows,q,states,idx,pre_nodes[0])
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
pos={key:tuple(q+1+row_index(s,key[1]+1 if key[0]=='r' else 0)*(N.width(q)+22)+N.width(q)-1 for s,u,v in g)
     for key,g in groups.items()}
E=bytearray(N.serialize(rows,q,5))
assert all(not E[i] for pp in pos.values() for i in pp)
# Verify actual handoff through physical native steps, independently of pure codec.
def mk(F):
 return N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
def actual_comp(F):
 M=mk(F)
 while M.s!=pre_nodes[0]:
  assert M.s<q
  M.step();assert M.t<200*(len(F)+2)**2
 assert M.h==len(F)+1 and M.head[0]==1 and M.head[1]==1 and not any(M.tapes[1].values())
 C=[];i=1
 while M.tapes[0].get(i,0):
  C.append(M.tapes[0][i]-1);i+=1
 assert {k:v for k,v in M.tapes[0].items() if v}=={i+1:b+1 for i,b in enumerate(C)}
 assert tuple(C)==codec.enc(F) and codec.dec(C)==tuple(F)
 return M.t
checks=0; maxpre=0
for n in range(10):
 for F in product((0,1),repeat=n):
  maxpre=max(maxpre,actual_comp(F));checks+=1
rng=random.Random(3089)
for F in [tuple([1,0,0]*k) for k in (1,2,3,7,8,15,16,31,32,63,64)]+[F0,F1]+[tuple(rng.randrange(2) for j in range(n)) for n in (10,15,32,63,100)]:
 maxpre=max(maxpre,actual_comp(F));checks+=1
print('actual native prelude states',len(states),'raw roundtrip checks',checks,'max prelude steps',maxpre,
      'raw/compact lengths',len(F0),len(C0),'all malformed/raw strict bits retained')
def bits(g,j):return tuple(E[i] for i in pos[g][j*h:(j+1)*h])
def obs():
 bs=[bits(g,j) for g in groups for j in range(len(pos[g])//h)]
 return sum(map(sum,bs))%2,sum(b[0]*b[1] for b in bs)%2
obs0=obs()
fib=[]
def activate(g,j):
 assert not any(E[i] for i in pos[g])
 valid=[]
 for ds in product((0,1),repeat=h):
  for i,b in enumerate(ds):E[pos[g][j*h+i]]=b
  if obs()==obs0:valid.append(ds)
  for i in range(h):E[pos[g][j*h+i]]=0
 assert len(valid)%2==0 and len(valid)>1
 ds=next(d for d in valid if any(d));fib.append(len(valid))
 for i,b in enumerate(ds):
  if b:
   E[pos[g][j*h+i]]=1;s,u,v=groups[g][j*h+i]
   put(s,g[1]+1 if g[0]=='r' else 0,v)
 assert obs()==obs0
def record(F,submitted,w):
 M=mk(F);H=[Q.snap(M)]
 while M.s<q:
  M.step();H.append(Q.snap(M));assert M.t<200*(len(F)+2)**2+q
 sign=M.s==q;d=12
 r=Q.build(E,F,H,d,w if sign else None)
 ok=Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(submitted),r,(q,rows))
 assert ok==(sign or not N.raw_verify(F,submitted))
 return sign,ok,r
wa=(0,)*15+(1,);wb=(0,)*16
assert N.raw_verify(F0,wa) and N.raw_verify(F1,wb)
b0,b1=C0[j],C1[j]
activate(('r',b0),1)
assert not record(F0,wa,wa)[1]
activate(('e',1),0)
s,ok,r0=record(F0,(),wa);assert s and ok
activate(('r',b1),0)
assert record(F0,(),wa)[2]==r0
assert not record(F1,wb,wb)[1]
activate(('e',0),0)
assert record(F0,(),wa)[2]==r0
s,ok,r1=record(F1,(),wb);assert s and ok
assert E==bytearray(N.serialize(rows,q,5)) and N.parse(E,5)==(q,tuple(rows))
print('actual compact router total states',q,'even fibers',fib,'native Q checks',6,
      'actual raw elapsed',r0.t,r1.t,'literal trace bits',len(r0.trace),len(r1.trace),
      'earlier full raw physical packet preserved')
