from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q,wide_alias as A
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
def core_time(m,body):return 8*m+50+31*len(body)+sum(4*(i+1)+7 for cl in body for i,_ in cl)
def suffix_time(m,K,cs):return sum(34*z+149+len(P.H[c])+(4*z+17 if c!=P.NONE else 0) for z,c in enumerate(cs,m))+m+len(cs)+len(K)+6
def prep(F,body=None):
 M=mk(F);first=None
 while M.s!=pre_nodes[0]:
  assert M.s<q,(M.s,M.t,M.h,M.head);M.step();assert M.t<30*(len(F)+20)
  if first is None and M.s<len(ss) and ss[M.s] == P.header(0,P.UNKNOWN): first=M.t
 assert M.h==len(F)+1 and M.head[0]==1 and all(M.tapes[t].get(M.head[t],0)==0 for t in (1,2))
 i=1;v=[]
 while M.tapes[0].get(i,0):v.append(M.tapes[0][i]-1);i+=1
 assert tuple(v)==A.key(F),(F,v,A.key(F))
 d=A.decode(F)
 if d is not None:
  assert first is not None and M.t==first+suffix_time(d[0],A.key(F),d[3]),(M.t,first,suffix_time(d[0],A.key(F),d[3]))
  if body is not None:assert first==core_time(d[0],body),(first,core_time(d[0],body),d[0],body)
 return M.t
rng=Random(3121);checks=valid=invalid=val=0;mx=0
for n in range(7):
 for F in product(range(2),repeat=n):
  mx=max(mx,prep(F));checks+=1;invalid+=1
for m0 in range(2,7):
 for b in range(4):
  body=[[ (rng.randrange(m0),bool(rng.randrange(2))) for _ in range(rng.randrange(4))] for _ in range(b)]
  ts=[(1,1,1,1),(1,0,1,0),(1,0,1,0)];cs=[1,0,1]
  F=A.alias(m0,body,ts,cs);assert A.decode(F) is not None;mx=max(mx,prep(F,body));checks+=1;valid+=1
  for a in product(range(2),repeat=m0):
   w=A.lift(F,a);assert A.project(F,w)==a
   assert N.raw_verify(F,w)==N.raw_verify(A.keycore(m0,body),a);val+=1
  for bad in (F[:-1],A.alias(m0,body,ts,[1,1,1]),A.alias(m0,body+[[(m0,True)]],ts,cs)):
   assert A.decode(bad) is None;mx=max(mx,prep(bad));checks+=1;invalid+=1
print('wide actual grammar checks',checks,'accepted',valid,'fallback',invalid,'Val tests',val,'max prep ticks',mx,flush=True)
# Hybrid actual fixture, active group bits choose proof-bearing raw variants.
def write(g,offset,bs):
 for i,b in enumerate(bs):
  s,u,v=groups[g][offset+i];a=g[1]+1 if g[0]=='r' else 0
  put(s,a,v if b else u)
  pos=q+1+ri(s,a)*Rlen+N.width(q)-1;E[pos]=b
  assert E[q+1+ri(s,a)*Rlen:q+1+(ri(s,a)+1)*Rlen]==rowbits(rows[ri(s,a)])
def read(g,offset=0):
 return tuple(E[q+1+ri(s,g[1]+1 if g[0]=='r' else 0)*Rlen+N.width(q)-1] for s,u,v in groups[g][offset:offset+h])
Ag=('r',keys[0][j]);Bg=('r',keys[1][j]);Ae=('e',1);Be=('e',0)
memo={};write(Ag,h,(1,0,0))
def raw(i,extra):
 # claim1 on first constant gate, claim0 via negation next; all metadata physical.
 return A.alias(m,bodies[i],[(1,1,1,1)] if extra else [],[1] if extra else [])
def teacher(i,Z):
 active=any(read(Bg));x=read(Be)
 if i==0:
  F=raw(0,active);return F,A.lift(F,(0,0,0)) if active else ()
 if i==1:
  F=raw(2,any(x));return F,A.lift(F,(0,0,0)) if x[0] else ()
 if x[0]:
  F=A.alias(m,bodies[1]+[[(0,bool(b))] for b in x[1:]],[],[]);return F,(1,0,0)
 F=raw(1,Z[1].t%2==0);return F,A.lift(F,(1,0,0))
checksQ=0
def run(maxround=3):
 global checksQ
 Z=[];Fs=[];signs=[];passes=[]
 for i in range(maxround):
  F,w=teacher(i,Z);k=A.key(F);M=mk(F);H=[Q.snap(M)]
  while M.s<q:
   M.step();H.append(Q.snap(M));assert M.t<30*(len(F)+20)+q
  sign=M.s==q;z=Q.build(E,F,H,15,A.lift(F,memo[k]) if sign else None)
  ok=Q.check_q(E,Q.mark(F),Q.mark([1]*15),Q.mark(w),z,(q,rows));checksQ+=1
  assert ok==(sign or not N.raw_verify(F,w))
  Z.append(z);Fs.append(F);signs.append(int(sign));passes.append(ok)
  if not ok:break
 return Fs,Z,signs,passes
r0=run(2);assert all(r0[3]) and r0[2]==[0,0]
# F fiber canonical keys constant, but no preserved A-invalidity nonzero choice.
full=validf=0
for x in product(range(2),repeat=h):
 write(Bg,0,x);F,w=teacher(0,[]);Fc,wc=teacher(1,[])
 assert A.key(F)==keys[0] and A.key(Fc)==keys[2];full+=1
 validf+=not N.raw_verify(F,w)
assert (full,validf)==(8,1)
write(Bg,0,(0,1,0));bad=run();assert bad[3]==[False]
memo[keys[0]]=A.project(bad[0][0],teacher(0,[])[1]);write(Ae,0,(1,0,0))
mid=run();assert mid[2]==[1,0,0] and mid[3]==[True,True,False]
# V fiber x0=0 preserves C-invalidity; W3 exact canonical key then B.
class Stub:t=2
vcount=0;fc=[]
for x in product(range(2),repeat=h):
 write(Be,0,x);F,w=teacher(1,[]);passing=not N.raw_verify(F,w)
 assert passing==(not bool(x[0]))
 F3,_=teacher(2,[Stub(),Stub()]);k3=A.key(F3)
 if passing:assert k3==keys[1];vcount+=1
 else:assert len(k3)>len(keys[1])
 # Actual extra unit clause signs at offset +5, padded to full key.
 padded=k3+(0,)*(len(keys[1])+15*(h-1)-len(k3))
 col=[padded[len(keys[1])+15*i+5] for i in range(h-1)]
 assert col==[int(x[0] and not b) for b in x[1:]]
 fc.append([int(len(k3)>len(keys[1]))]+col)
r=0
for j0 in range(h):
 p=next((i for i in range(r,len(fc)) if fc[i][j0]),None)
 if p is not None:
  fc[r],fc[p]=fc[p],fc[r]
  for i in range(r+1,len(fc)):
   if fc[i][j0]:fc[i]=[a^b for a,b in zip(fc[i],fc[r])]
  r+=1
assert r==h and vcount==4
write(Be,0,(0,0,0))
memo[keys[1]]=(1,0,0)
write(Be,0,(0,1,0));end=run();assert end[2]==[1,0,1] and all(end[3])
print('wide genuine hybrid actual Q',checksQ,'F fiber',full,'V-invalidity fiber',validf,'later V fiber',vcount,'exact full output rank',r,'early fail',len(bad[0]),'signs',mid[2],end[2],'raw lengths',len(r0[0][0]),len(mid[0][0]),len(end[0][1]),'elapsed',r0[1][0].t,mid[1][0].t,end[1][1].t,flush=True)
