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
sys.path.insert(0,str(R/"C3145_C3152/D3146"))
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
# Eight raw table positions encode affine (linear + offsets) observations.
# First four are coordinate basis; last four redundant cross-parity forms.
masks=(1,2,4,8,3,12,5,10)
offset=(0,1,0,1,1,0,1,0)
def affine(mask,x): return sum(x[i] for i in range(h) if mask>>i&1)%2
def rank(v):
 p={}
 for y in v:
  while y:
   i=y.bit_length()-1
   if i in p:y^=p[i]
   else:p[i]=y;break
 return len(p)
# Derive actual dynamic addresses using previous observed bit: two paths
# have intentionally different redundant positions. Keep precise payload.
def observe(D,F,H,clock,t):
 g,r=divmod(t,4);j=S.sign_address(A,D,g,r)
 b=D.bit(A,j);assert b==F[j]
 # Real trace read at previous selected source index: address depends
 # only on t and b, same protected path and fixed metadata. It adds no
 # additional input rank, though actual full row-index arithmetic is paid.
 u=1+t;jj=S.source_trace_address(q,N.width(q),D,R0,u,R0.at(u)[0])
 assert C.tracebit(A,idx,pre_nodes[0],q,N.width(q),D,R0,jj)==physical_bit(H,F,jj)==1
 ci=14*(len(H))+(len(H)-1 if b else len(H)-2)
 assert C.clockbit(D,R0,14,ci)==clock[ci]==b
 return b
def read_path(D,F,H,clock,complete):
 out=[];t=0
 b=observe(D,F,H,clock,t);out.append((t,b))
 # Observe another independently chosen basis coordinate.
 t=2 if b else 1
 c=observe(D,F,H,clock,t);out.append((t,c))
 # A truly adaptive, algebraically redundant cross-parity read.
 t=6 if t==2 else 4
 d=observe(D,F,H,clock,t);out.append((t,d))
 assert masks[t]==masks[out[0][0]]^masks[out[1][0]]
 if complete:
  seen={masks[t] for t,b in out if masks[t] in (1,2,4,8)}
  for t in range(4):
   if masks[t] not in seen:out.append((t,observe(D,F,H,clock,t)))
 return tuple(out)
paths={};fulls={};Hbase=None;allQ=0;data=0;observations=0
for x in product((0,1),repeat=h):
 write(Be,0,x)
 # Raw low sign complements table polarity, so source emitted table row
 # is exact complement of coded affine bit; descriptor generation itself
 # reads private bits with explicit affine forms, not uncharged.
 bits=[affine(mask,x)^c for mask,c in zip(masks,offset)]
 tab=[tuple(1-b for b in bits[i:i+4]) for i in range(0,8,4)]
 D,F,H,R1=get(m,bodies[0],(2,2),tab)
 assert (R1.starts,R1.runs,R1.n)==shape
 if Hbase is None:
  Hbase=H
  z=Q.build(E,F,H,14)
  assert Q.check_q(E,Q.mark(F),Q.mark([1]*14),Q.mark(()),z,(q,rows));allQ+=1
 else:
  # Complete original physical row state/tapes identical despite raw data.
  assert H==Hbase
 clock=Q.pack_clock(len(F),len(H)-1,14)
 paths[x]=read_path(D,F,H,clock,False)
 fulls[x]=read_path(D,F,H,clock,True)
 observations+=len(paths[x])+len(fulls[x])
 for t in range(8):assert F[S.sign_address(A,D,*divmod(t,4))]==bits[t];data+=1
 # Source reconstitutes literal target from basis reads alone.
 got={t:b^offset[t] for t,b in fulls[x] if t<4}
 recovered=tuple(got[t] for t in range(4));assert recovered==x
 raw=tuple(N.encode_formula([[(0,not b) for b in recovered]]));assert N.raw_verify(raw,(1-x[0],))
# Exact selected adaptive transcript equals affine measurement equations,
# including redundant read; all 16 membership tests on every baseline.
n=0;fibers=set();fullsizes=set()
for x,path in paths.items():
 rho=rank([masks[t] for t,b in path]);assert rho==2
 eq={y for y in paths if all(affine(masks[t],y)^offset[t]==b for t,b in path)}
 actual={y for y,p in paths.items() if p==path}
 assert eq==actual and len(eq)==2**(h-rho)==4
 fibers.add(len(eq));n+=len(paths)
 path=fulls[x];rho=rank([masks[t] for t,b in path]);assert rho==4
 eq={y for y in paths if all(affine(masks[t],y)^offset[t]==b for t,b in path)}
 actual={y for y,p in fulls.items() if p==path}
 assert eq==actual=={x};fullsizes.add(len(eq));n+=len(paths)
assert fibers=={4} and fullsizes=={1}
# Menu lower bound: fixed ≤r=2 literal targets cannot cover four-code
# partial path despite three raw, trace and clock observations.
targets={x:tuple(N.encode_formula([[(0,not b)for b in x]])) for x in paths}
assert len(set(targets.values()))==16
for p in set(paths.values()):
 X0=[x for x in paths if paths[x]==p];assert len(X0)==4
 assert all(sum(targets[x] in menu for x in X0)<=2 for menu in product(targets.values(),repeat=2))
print('actual affine raw adaptive',q,'native aliases',len(paths),'all physical snapshots identical',len(Hbase),'raw table bits',data,'actual raw/trace/clock triples',observations,'fiber tests',n,'partial path distinct',len(set(paths.values())),'rank2 size4','complete rank4 size1','Q',allQ,'literal target Val',len(targets),'menus',len(set(paths.values()))*16**2,flush=True)
