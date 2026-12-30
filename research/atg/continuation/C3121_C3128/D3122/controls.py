from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
sys.path.insert(0,str(R/"C3113_C3120/R3113"))
import packed_q as Q, proof_chain as A
import indexed_claims as I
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

rng=Random(3122)
rowschecked=twins=ordinarymax=jumpmax=0
# Each claimed row is actually checked; unrestricted rows differ across
# table variants. Physical prelude is independent of those free values.
def mk_tables(b,cs):
    know=A.INITIAL;ts=[]
    for c in cs:
        ts.append(tuple(c if c!=A.NONE and A.allowed(b,know,x,y) else rng.randrange(2)
                         for x,y in product(range(2),repeat=2)))
        know=A.UNKNOWN if c==A.NONE else c
    return ts
for b in (0,1):
 for cs in ((),(0,),(1,),(2,),(1,0,2),(2,1,0),(0,1,0,2)):
  D=I.Desc([(len(cs),cs)] if cs else [])
  assert D.raw()==A.raw_length(cs) and D.elapsed()==A.elapsed(cs)
  snapshots=[]
  for variant in range(2):
   F=A.alias(b,mk_tables(b,cs),cs);assert A.decode(F) is not None
   M=mk(F);cur=[]
   while True:
    s,h,oh,ch,out,cnt,ordinary,jumps=I.snapshot(A,idx,nodes[0],b,D,M.t)
    snap=Q.snap(M)
    assert (s,h,oh,ch)==(M.s,M.h,M.head[0],M.head[1]),(b,cs,M.t,(s,h,oh,ch),(M.s,M.h,*M.head[:2]))
    assert snap[4][0]==tuple((j+1,1+a) for j,a in enumerate(((1,)+C.CORE[b])[:out]))
    assert snap[4][1]==tuple((j,2) for j in range(1,cnt+1))
    assert snap[3][2:]==(0,0,0) and snap[4][2:]==((),(),())
    cur.append(snap);rowschecked+=1
    ordinarymax=max(ordinarymax,ordinary);jumpmax=max(jumpmax,jumps)
    if M.s==nodes[0]:break
    M.step()
   assert M.t==D.elapsed() and M.head[1]==len(cs)+4
   snapshots.append(cur)
  assert snapshots[0]==snapshots[1];twins+=len(snapshots[0])
# Same aggregate count/weight and raw total length/time, different ordering
# need different claim lookup: gates z=2,5 vs z=3,4.
d1=I.Desc([(4,(1,2,2,1))]);d2=I.Desc([(4,(2,1,1,2))])
assert d1.sums(4)==d2.sums(4) and d1.raw()==d2.raw() and d1.elapsed()==d2.elapsed()
assert any(I.snapshot(A,idx,nodes[0],1,d1,t)[:6]!=I.snapshot(A,idx,nodes[0],1,d2,t)[:6] for t in range(36,75))
# Actual old Q on a recognized proof-bearing positive after actual end repair.
bits=0;native=0
for patch in (False,True):
 if patch:
  s,u,v=ends[0];put(s,0,v);i=ri(s,0);E[q+1+i*Rlen:q+1+(i+1)*Rlen]=rowbits(rows[i])
 cs=(1,)
 D=I.Desc([(1,cs)]);F=A.alias(1,mk_tables(1,cs),cs)
 M=mk(F);H=[Q.snap(M)]
 while M.s<q:M.step();H.append(Q.snap(M))
 assert (M.s==q)==patch
 w=A.lift(F,(1,0));assert N.raw_verify(F,w)
 z=Q.build(E,F,H,14,w if patch else None)
 assert Q.check_q(E,Q.mark(F),Q.mark([1]*14),Q.mark(w),z,(q,rows))==patch;native+=1
 bw=N.width(q);header=(q+2)*bw;rl=q+2+len(F)+2+15*(M.t+1)
 for j0 in [0,header-1,header,header+D.elapsed()*rl,header+(D.elapsed()+1)*rl-1]+[
             rng.randrange(header+(D.elapsed()+1)*rl) for _ in range(600)]:
  assert I.trace_cell(A,idx,nodes[0],q,bw,1,D,M.t,j0)==z.trace[j0];bits+=1
 S=H[-1];assert S[2]==len(F)+1 and S[3]==(29,5,0,0,0)
 assert S[4][1]==tuple((i,2) for i in range(1,5))
# Exact huge descriptor with two distinct periodic segments, no materialized raw/tape.
D=I.Desc([(10**9,(1,0,2)),(10**6,(2,))])
for tt in (0,36,D.gate(10**8),D.gate(D.k),D.elapsed()):
 s,h,oh,ch,out,cnt,o,jj=I.snapshot(A,idx,nodes[0],1,D,tt)
 if tt==D.elapsed():assert (s,h,oh,ch,out,cnt)==(nodes[0],D.raw()+1,1,D.k+4,28,D.k+3)
print('proof chain actual q',q,'native snapshot rows',rowschecked,'different accepted-table rows equal',twins,
      'ordinary max',ordinarymax,'jump max',jumpmax,'indexed actual trace bits',bits,'genuine Q',native,
      'equal-total different-prefix obstruction checked','huge periodic descriptor k',D.k,'raw length',D.raw())
