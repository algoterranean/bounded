from pathlib import Path
from itertools import product
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
sys.path.insert(0,str(R/"C3105_C3112/R3105"))
import chain_alias as A
import indexed as I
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

rng=random.Random(3114)
rowschecked=0;maxjump=0;maxordinary=0;twins=0
for b in (0,1):
 for k in range(5):
  actual=[]
  for variant in (0,1):
   tables=[tuple(rng.randrange(2) for _ in range(4)) for _ in range(k)]
   F=A.alias(b,tables)
   assert len(F)==I.N(k) and A.elapsed(k)==I.P(k)
   M=mk(F);cur=[]
   while True:
    s,raw,oh,ch,out,cnt,ordinary,jumps=I.snapshot(A,idx,pre_nodes[0],b,k,M.t)
    snap=Q.snap(M)
    assert (s,raw,oh,ch)==(M.s,M.h,M.head[0],M.head[1]),(b,k,M.t,(s,raw,oh,ch),(M.s,M.h,*M.head[:2]))
    assert snap[4][0]==tuple((j+1,1+a) for j,a in enumerate(core[b][:out]))
    assert snap[4][1]==tuple((j,2) for j in range(1,cnt+1))
    assert snap[3][2:]==(0,0,0) and snap[4][2:]==((),(),())
    cur.append(snap)
    rowschecked+=1;maxjump=max(maxjump,jumps);maxordinary=max(maxordinary,ordinary)
    if M.s==pre_nodes[0]:break
    M.step()
   assert M.t==I.P(k) and M.head[1]==k+4
   actual.append(cur)
  assert actual[0]==actual[1];twins+=len(actual[0])
# Two actual native complete traces/Q with matching independent indexed bits.
for key,target in ((0,1),(1,0)):
 g=('r',core[key][j]);i=target*h;E[pos[g][i]]=1;s,u,v=groups[g][i];put(s,g[1]+1,v)
# positive only key1, key0 NO tested with invalid empty submitted witness
g=('e',0);E[pos[g][0]]=1;s,u,v=groups[g][0];put(s,0,v)
checks=0;native=0
for b,k in ((0,0),(1,1)):
 F=A.alias(b,[tuple(rng.randrange(2) for _ in range(4)) for _ in range(k)])
 M=mk(F);H=[Q.snap(M)]
 while M.s<q:M.step();H.append(Q.snap(M))
 sign=M.s==q;assert sign==(b==1)
 w=A.lift(F,(1,0)) if sign else None
 assert not sign or N.raw_verify(F,w)
 z=Q.build(E,F,H,12,w)
 assert Q.check_q(E,Q.mark(F),Q.mark([1]*12),Q.mark(()),z,(q,rows));native+=1
 bw=N.width(q);header=(q+2)*bw;rl=q+2+len(F)+2+15*(M.t+1)
 for j0 in [0,header-1,header,header+I.P(k)*rl,header+(I.P(k)+1)*rl-1]+[
             rng.randrange(header+(I.P(k)+1)*rl) for _ in range(1000)]:
  assert I.trace_cell(A,idx,pre_nodes[0],q,bw,b,k,M.t,j0)==z.trace[j0]
  checks+=1
 # Terminal counter and output exact, no truth table cells left elsewhere.
 S=H[-1];assert S[2]==len(F)+1 and S[3]==(29,k+4,0,0,0)
 assert S[4][0]==tuple((j+1,1+a) for j,a in enumerate(core[b]))
 assert S[4][1]==tuple((j,2) for j in range(1,k+4))
assert E==bytearray(N.serialize(rows,q,5)) and N.parse(E,5)==(q,tuple(rows))
# Very large descriptor only: no raw or trace allocated.
large=10**9
for tt in (0,36,I.gate_start(large//2),I.gate_start(large+2),I.P(large)):
 s,h,oh,ch,out,cnt,o,jj=I.snapshot(A,idx,pre_nodes[0],1,large,tt)
 if tt==I.P(large):assert (s,h,oh,ch,out,cnt)==(pre_nodes[0],I.N(large)+1,1,large+4,28,large+3)
print('actual chain q',q,'native snapshot rows',rowschecked,'different-table identical rows',twins,
 'ordinary transitions max',maxordinary,'jump loops max',maxjump,'indexed trace bits',checks,
 'genuine Q',native,'large descriptor k',large,'without materialized raw',I.N(large))
