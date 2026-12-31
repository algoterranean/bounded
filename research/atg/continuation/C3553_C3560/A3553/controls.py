"""Exact actual Full bad modes and noninitial malformed-return fixtures."""
from pathlib import Path
from itertools import product
import sys,hashlib
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N
X=Full(); assert (X.q,N.width(X.q))==(2202,12)
def sid(t):return X.ids[('run',('verify',t))]
def tok(mode,sg=0,hit=0,cap=0,seen=1,k=0,val=0):return N.tok(mode,sg,hit,cap,seen,k,val)
def codebits(t):return tuple((t>>j)&1 for j in (2,1,0))
def mode_id(md,sg,hit,cap,seen):
 if md=='outside':return 1300 if cap else 1297 if seen else 1199
 if md=='inside':return ((1212,1269),(1270,1271))[hit][cap]
 if md=='first':return (((1224,1223),(1296,1295)),((1299,1298),(1302,1301)))[hit][cap][sg]
 if md=='stroke':return (((1243,1242),(1356,1355)),((1358,1357),(1360,1359)))[hit][cap][sg]
 raise AssertionError(md)
allowed={'outside':(0,), 'inside':(1,2,3),'first':(4,), 'stroke':(4,5)}
rows=set();digest=hashlib.sha256();modes=0
def ck(s,a,tr,d,wr,mv,im):
 rec=(s,a,tr,d,wr,mv,im)
 if rec in rows:return
 rows.add(rec)
 for w0,w1,w3,w4 in product(range(3),repeat=4):
  r=X.row(s,a,(w0,w1,tr,w3,w4));assert(r.dest,r.actions[2],r.actions[8],r.actions[5])==(d,wr,mv,im),rec
  digest.update(bytes(N.bits(r.dest,12)))
  for v in r.actions:digest.update(bytes(N.bits(v,2)))
for state in X.states:
 if len(state)!=2 or state[0]!='run' or state[1][0]!='verify':continue
 v=state[1][1]
 if v[0]!='tok':continue
 _,md,sg,hit,cap,seen,k,val=v
 if k:continue
 modes+=1;s=sid(v);assert s==mode_id(md,sg,hit,cap,seen)
 for tr in range(3):
  if md!='outside':ck(s,3,tr,228,tr,1,1)
  for a0 in (0,1):
   s1=sid(tok(md,sg,hit,cap,seen,1,a0));ck(s,a0+1,tr,s1,tr,1,2);ck(s1,3,tr,228,tr,1,1)
   for a1 in (0,1):
    s2=sid(tok(md,sg,hit,cap,seen,2,2*a0+a1));ck(s1,a1+1,tr,s2,tr,1,2);ck(s2,3,tr,228,tr,1,1)
    for a2 in (0,1):
     if 4*a0+2*a1+a2 not in allowed[md]:ck(s2,a2+1,tr,228,tr,1,1)
print('actual token-boundary modes',modes,'selected malformed/truncated rows',81*len(rows),'serialized actual row SHA',digest.hexdigest())
# Prepared actual returned output with wholly valid all-hit prefixes,
# followed by malformed suffix in each mode. No host parser substitution.
# Candidate truth bits chosen so preceding literals are true.
cases=steps=seen_modes=0;complete=truncated=unfinished=0
for width in range(1,5):
 for w in product((0,1),repeat=width):
  lit=[(width-1,bool(w[-1]))]
  for clauses in range(1,4):
   prefix=tuple(N.encode_formula([lit]*clauses))
   # open, sign for value of w[0], first stroke, optional extra strokes.
   sign=2 if w[0] else 3
   for md,suffix_tokens in [('outside',()),('inside',(0,)),('first',(0,sign)),('stroke',(0,sign,4))]:
    suffix=tuple(b for t in suffix_tokens for b in codebits(t));boundary=len(prefix)+len(suffix)+1
    possibilities=[(codebits(t),'complete') for t in range(8) if t not in allowed[md]]
    possibilities += [(b,'truncated') for k in (1,2) for b in product((0,1),repeat=k)]
    if md!='outside':possibilities+= [((),'unfinished')]
    for bad,kind in possibilities:
     raw=prefix+suffix+bad
     m=N.Machine(raw,5,X.q,X.row);m.s=1191;m.h=len(raw)+1;m.head=[1,2,width+1,3,4]
     m.tapes=[{1:2},{2:1},{0:2,**{j+1:b for j,b in enumerate(w)}},{3:1},{4:2}]
     reached=False
     while m.s!=228:
      assert m.s<X.q
      state=X.states[m.s]
      if m.h==boundary and len(state)==2 and state[0]=='run' and state[1][0]=='verify':
       spec=state[1][1]
       if spec[0]=='tok' and spec[1]==md and spec[-2]==0:reached=True
      m.step();assert m.t<1000
     assert reached and not N.raw_verify(raw,w),(width,w,clauses,md,bad,kind,m.t,reached,N.raw_verify(raw,w),prefix,suffix)
     assert m.tapes[2][width+1]==2 and m.tapes[2][0]==2
     assert tuple(m.tapes[2].get(j+1,0) for j in range(width))==w
     cases+=1;steps+=m.t
     if kind=='complete':complete+=1
     elif kind=='truncated':truncated+=1
     else:unfinished+=1
print('noninitial malformed actual returned histories',cases,'complete/truncated/unfinished',complete,truncated,unfinished,'steps',steps)
