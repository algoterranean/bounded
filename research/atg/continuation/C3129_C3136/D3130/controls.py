from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
sys.path.insert(0,str(R/"C3121_C3128/R3121"))
import packed_q as Q,wide_alias as A
import indexed_wide as I
from indexed_claims import Desc
N=Q.N;A.setup(N);P=A.P
ss,idx=A.states();nxt=len(ss);h=3;B=2;m=3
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

rng=Random(3130)
rowschecked=rawchecks=maxordinary=maxjump=0
fixtures=[(2,[],()),(3,[[]],()),(4,[[(0,True),(3,False)],[],[(2,True)]],(2,1)),
          (6,[[(5,False),(0,True),(1,False)],[(4,True)]],(1,0,2)),
          (9,[[(8,True)],[],[(2,True),(8,False)]],(2,2,1))]
for m0,body,cs in fixtures:
    D=I.Wide(m0,body,Desc([(len(cs),cs)] if cs else []))
    ts=[(c,c,c,c) if c!=2 else tuple(rng.randrange(2) for _ in range(4)) for c in cs]
    F=A.alias(m0,body,ts,cs);assert A.decode(F) is not None
    # Representative variable sign bits may differ; raw descriptor check
    # uses the representative accepted constant table instead.
    rep=A.alias(m0,body,[(0,)*4 if c==2 else (c,)*4 for c in cs],cs)
    assert D.n()==len(F)
    for h0 in range(len(rep)+2):
        assert D.rawsym(A,h0)==N.read_input(rep,h0);rawchecks+=1
    assert tuple(D.keybit(i) for i in range(D.keyLen))==A.key(F)
    M=mk(F)
    while True:
        s,h0,oh,ch,kh,out,cnt,tc,o,jj=I.snapshot(A,idx,pre_nodes[0],D,M.t)
        snap=Q.snap(M)
        assert (s,h0,oh,ch,kh)==(M.s,M.h,*M.head[:3]),(m0,body,M.t,(s,h0,oh,ch,kh),(M.s,M.h,*M.head[:3]))
        assert snap[4][0]==tuple((i+1,1+D.keybit(i)) for i in range(out))
        assert snap[4][1]==tuple((i,2) for i in range(1,cnt+1))
        assert snap[4][2]==tuple((i,2) for i in range(1,tc+1))
        assert snap[3][3:]==(0,0) and snap[4][3:]==((),())
        rowschecked+=1;maxordinary=max(maxordinary,o);maxjump=max(maxjump,jj)
        if M.s==pre_nodes[0]:break
        M.step()
    assert M.t==D.elapsed()
# Distinct physical literal sign patterns but equal count/name-length/time.
D1=I.Wide(3,[[(0,False),(0,True)]],Desc([]))
D2=I.Wide(3,[[(0,True),(0,False)]],Desc([]))
assert (D1.n(),D1.elapsed(),D1.keyLen)==(D2.n(),D2.elapsed(),D2.keyLen)
assert tuple(D1.keybit(i) for i in range(D1.keyLen))!=tuple(D2.keybit(i) for i in range(D2.keyLen))
# Genuine old Q complete records for actual allocated A/B keys.
write(Ag,h,(1,0,0));write(Bg,0,(1,0,0));write(Be,0,(1,0,0))
bitschecked=0;native=0
for target,cs in ((0,()),(1,(1,))):
    D=I.Wide(m,bodies[target],Desc([(len(cs),cs)] if cs else []))
    F=A.alias(m,bodies[target],[(1,1,1,1)]*len(cs),cs)
    M=mk(F);H=[Q.snap(M)]
    while M.s<q:M.step();H.append(Q.snap(M))
    sign=M.s==q;assert sign==(target==1)
    w=A.lift(F,(1,0,0)) if sign else None
    z=Q.build(E,F,H,14,w)
    assert Q.check_q(E,Q.mark(F),Q.mark([1]*14),Q.mark(()),z,(q,rows));native+=1
    bw=N.width(q);header=(q+2)*bw;rl=q+2+len(F)+2+15*(M.t+1)
    for jj in [0,header-1,header,header+D.elapsed()*rl,header+(D.elapsed()+1)*rl-1]+[rng.randrange(header+(D.elapsed()+1)*rl) for _ in range(600)]:
        assert I.tracebit(A,idx,pre_nodes[0],q,bw,D,M.t,jj)==z.trace[jj];bitschecked+=1
# Huge declared name runs, no raw or tape expansion, exact boundary arithmetic.
big=I.Wide(10**9,[[(10**9-1,True),(0,False)],[]],Desc([(10**6,(0,1,2))]))
for t in (0,big.declT,big.bodyT,big.coreT,big.elapsed()):
 s0,h0,oh,ch,kh,out,cnt,tc,o,jj=I.snapshot(A,idx,pre_nodes[0],big,t)
 if t==big.elapsed():assert (s0,h0,oh,ch,kh,out,cnt,tc)==(pre_nodes[0],big.n()+1,1,big.m+big.D.k+2,0,big.keyLen,big.m+big.D.k+1,0)
print('wide exact indexed q',q,'physical native snapshots',rowschecked,'raw descriptor bits',rawchecks,
      'max actual ordinary/jumps',maxordinary,maxjump,'indexed native trace bits',bitschecked,'genuine Q',native,
      'equal metadata different physical polarity key','large m',big.m,'k',big.D.k,'raw bits',big.n())
