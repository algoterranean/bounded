"""Actual Full incomplete sign/stroke stems and earlier unsafe prefix reset."""
from pathlib import Path
from itertools import product
import sys,hashlib
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N
X=Full();assert (X.q,N.width(X.q))==(2202,12)
def sid(t):return X.ids[('run',('verify',t))]
def tok(mode,sg=0,hit=0,cap=0,seen=1,k=0,val=0):return N.tok(mode,sg,hit,cap,seen,k,val)
def bits(t):return tuple((t>>j)&1 for j in (2,1,0))
rows=set();digest=hashlib.sha256()
def ck(s,a,tr,d,wr,mv,im):
 rec=(s,a,tr,d,wr,mv,im)
 if rec in rows:return
 rows.add(rec)
 for w0,w1,w3,w4 in product(range(3),repeat=4):
  r=X.row(s,a,(w0,w1,tr,w3,w4));assert(r.dest,r.actions[2],r.actions[8],r.actions[5])==(d,wr,mv,im),rec
  digest.update(bytes(N.bits(r.dest,12)))
  for v in r.actions:digest.update(bytes(N.bits(v,2)))
for sg,hit,cap in product((0,1),repeat=3):
 inside=tok('inside',0,hit,cap,1);first=tok('first',sg,hit,cap,1);stroke=tok('stroke',sg,hit,cap,1)
 # 010 positive and 011 negative; actual sign stays origin and only input moves.
 s0=sid(inside);s1=sid(tok('inside',0,hit,cap,1,1,0));s2=sid(tok('inside',0,hit,cap,1,2,1))
 ck(s0,1,2,s1,2,1,2);ck(s1,2,2,s2,2,1,2);ck(s2,(1 if sg else 2),2,sid(first),2,1,2)
 # mandatory first4, at origin marker2
 f1=sid(tok('first',sg,hit,cap,1,1,1));f2=sid(tok('first',sg,hit,cap,1,2,2))
 ck(sid(first),2,2,f1,2,1,2);ck(f1,1,2,f2,2,1,2);ck(f2,1,2,sid(stroke),2,2,2)
 # actual repeated stroke4 allowed only payload bit; sentinel rejects 4 and 5
 t1=sid(tok('stroke',sg,hit,cap,1,1,1));t2=sid(tok('stroke',sg,hit,cap,1,2,2))
 for tr in range(3):
  ck(sid(stroke),2,tr,t1,tr,1,2);ck(t1,1,tr,t2,tr,1,2)
  ck(t2,1,tr,sid(stroke) if tr<2 else 228,tr,2 if tr<2 else 1,2 if tr<2 else 1)
 ck(t2,2,2,228,2,1,1)
print('new selected sign/first/stroke/sentinel actual rows',81*len(rows),'SHA',digest.hexdigest())
def run(raw,w):
 m=N.Machine(raw,5,X.q,X.row);m.s=1191;m.h=len(raw)+1;m.head=[1,2,len(w)+1,3,4]
 m.tapes=[{1:2},{2:1},{0:2,**{j+1:b for j,b in enumerate(w)}},{3:1},{4:2}]
 trace=[]
 while m.s!=228:
  assert m.s<X.q
  z=X.states[m.s]
  if len(z)==2 and z[0]=='run' and z[1][0]=='verify':
   v=z[1][1]
   if v[0]=='tok' and v[-2]==0:trace.append((v[1],m.h,m.head[2],m.t))
  m.step();assert m.t<1000
 assert not N.raw_verify(raw,w) and m.tapes[2][0]==2 and m.tapes[2][len(w)+1]==2
 assert tuple(m.tapes[2].get(j+1,0) for j in range(len(w)))==tuple(w)
 return m,trace
stem=early=steps=0;first_missing=stroke_missing=stroke_invalid=width_reset=0
for width in range(0,9):
 for p in (0,1):
  w=tuple(p for _ in range(width))
  sign=2 if p else 3
  prefix=tuple(N.encode_formula([[(0,bool(p))]])) if width else ()
  stem0=prefix+bits(0)+bits(sign)
  # sign alone, missing/truncated/wrong mandatory first.
  for tail in [(),(0,),(1,0),bits(0),bits(5),bits(7)]:
   raw=stem0+tail;m,trace=run(raw,w)
   assert ('first',len(stem0)+1,0) in [x[:3] for x in trace]
   first_missing+=1;stem+=1;steps+=m.t
  # actual complete first4 and arbitrary long extra4 runs, malformed suffix.
  for k in range(width+3):
   body=stem0+bits(4)*(k+1)
   for tail in [(),(1,),(0,1),bits(0),bits(1),bits(6),bits(7)]:
    raw=body+tail;m,trace=run(raw,w)
    visited=[x for x in trace if x[0]=='stroke' and x[1]>=len(stem0)+4]
    assert len(visited)==min(k,width)+1
    assert visited[-1][1]==len(stem0)+4+3*min(k,width) and visited[-1][2]==1+min(k,width)
    if k>width:width_reset+=1
    elif len(tail)<3:stroke_missing+=1
    else:stroke_invalid+=1
    stem+=1;steps+=m.t
  # Earlier complete clause is false or oversized, then arbitrary malformed tail.
  for bad in [[(0,not bool(p))],[(width,bool(p))]]:
   raw=tuple(N.encode_formula([bad]))+bits(7)+(1,0)
   m,trace=run(raw,w);assert m.h<=len(raw)-5
   early+=1;steps+=m.t
print('actual incomplete stem histories',stem,'first missing/bad',first_missing,'stroke missing/truncated',stroke_missing,
      'stroke wrong',stroke_invalid,'width-sentinel-before-suffix',width_reset,'earlier unsafe clauses',early,'physical rows',steps)
