"""Literal Full table short/invalid-token selected rows and actual returns."""
from pathlib import Path
from itertools import product
import sys,hashlib
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N
X=Full(); assert (X.q,N.width(X.q))==(2202,12)
def sid(t):return X.ids[('run',('verify',t))]
def tok(mode,sg=0,hit=0,cap=0,seen=1,k=0,val=0):return N.tok(mode,sg,hit,cap,seen,k,val)
rows=set();digest=hashlib.sha256()
def ck(s,a,tr,d,wr,mv,im):
    rec=(s,a,tr,d,wr,mv,im)
    if rec in rows:return
    rows.add(rec)
    for w0,w1,w3,w4 in product(range(3),repeat=4):
        rr=X.row(s,a,(w0,w1,tr,w3,w4));assert(rr.dest,rr.actions[2],rr.actions[8],rr.actions[5])==(d,wr,mv,im),rec
        digest.update(bytes(N.bits(rr.dest,12)))
        for v in rr.actions:digest.update(bytes(N.bits(v,2)))
def invalid_token(mode,sg,hit,cap,seen,t,tr):
    b0=(t>>2)&1;b1=(t>>1)&1;b2=t&1
    s=sid(tok(mode,sg,hit,cap,seen));s1=sid(tok(mode,sg,hit,cap,seen,1,b0));s2=sid(tok(mode,sg,hit,cap,seen,2,2*b0+b1))
    ck(s,b0+1,tr,s1,tr,1,2);ck(s1,b1+1,tr,s2,tr,1,2);ck(s2,b2+1,tr,228,tr,1,1)
# precise short sentinel rejection on either stroke4 or literal end5,
# every actual old-hit/old-cap/sign state.
for sg,hit,cap in product((0,1),repeat=3):
 for t in (4,5):invalid_token('stroke',sg,hit,cap,1,t,2)
short_count=81*len(rows)
# All structurally invalid complete token modes, all candidate trits.
for state in X.states:
 if len(state)!=2 or state[0]!='run':continue
 z=state[1]
 if z[0]!='verify':continue
 v=z[1]
 if v[0]!='tok':continue
 _,mode,sg,hit,cap,seen,k,val=v
 if k:
   for tr in range(3):ck(sid(v),3,tr,228,tr,1,1)
   continue
 allowed={'outside':(0,), 'inside':(1,2,3),'first':(4,), 'stroke':(4,5)}[mode]
 for t in range(8):
  if t not in allowed:
   for tr in range(3):invalid_token(mode,sg,hit,cap,seen,t,tr)
print('actual selected short rows',short_count,'all bad-token and truncated-prefix rows',81*len(rows),'serialized row SHA',digest.hexdigest())
# Actual short-width and earliest unsafe paths from returned output.
forms=[]
for v in range(1,13):
 for p in (False,True):
  forms += [[[(v,p)]],[[(0,p)],[(v,p)]],[[(0,p),(v,p)]],[[(0,not p)],[(v,p)]]]
short=short_steps=0
for clauses in forms:
 raw=tuple(N.encode_formula(clauses));mx=max(j for c in clauses for j,p in c)
 for width in range(mx+1):
  candidates={tuple(0 for _ in range(width)),tuple(1 for _ in range(width)),tuple(j%2 for j in range(width))}
  for w in candidates:
   for ip in (0,len(raw)+1):
    m=N.Machine(raw,5,X.q,X.row);m.s=1191;m.h=ip;m.head=[1,2,width+1,3,4]
    m.tapes=[{1:2},{2:1},{0:2,**{j+1:b for j,b in enumerate(w)}},{3:1},{4:2}]
    while m.s!=228:
      assert m.s<X.q;m.step();assert m.t<1000
    assert not N.raw_verify(raw,w) and m.tapes[2][width+1]==2 and m.tapes[2][0]==2
    assert tuple(m.tapes[2].get(j+1,0) for j in range(width))==w
    short+=1;short_steps+=m.t
# First non-open full token and truncated initial token. Native tests also
# cover all arbitrary suffixes of length 0..4 for each invalid first token.
malformed=bad_steps=0
raws=[r for l in (1,2) for r in product((0,1),repeat=l)]
raws += [tuple((t>>j)&1 for j in (2,1,0))+s for t in range(1,8) for l in range(5) for s in product((0,1),repeat=l)]
for raw in raws:
 for width in range(4):
  for w in product((0,1),repeat=width):
   m=N.Machine(raw,5,X.q,X.row);m.s=1191;m.h=len(raw)+1;m.head=[1,2,width+1,3,4]
   m.tapes=[{1:2},{2:1},{0:2,**{j+1:b for j,b in enumerate(w)}},{3:1},{4:2}]
   while m.s!=228:
    assert m.s<X.q;m.step();assert m.t<1000
   assert not N.raw_verify(raw,w) and m.tapes[2][width+1]==2
   malformed+=1;bad_steps+=m.t
print('short-width complete returned frames',short,'physical rows',short_steps)
print('malformed first/truncated token returned frames',malformed,'physical rows',bad_steps)
