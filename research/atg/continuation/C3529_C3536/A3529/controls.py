"""Actual Full verifier row IDs and physical return fixtures.
A genuine prepared returned output frame, no claim of admission or source simulation.
"""
from pathlib import Path
from itertools import product
import sys,hashlib
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N
X=Full(); assert (X.q,N.width(X.q))==(2202,12)
seal,left,inleft,outside,empty,reject=1191,1194,1197,1199,1204,228
assert X.ids[('run',('verify',('seal',)))]==seal
assert X.ids[('run',('verify',('left',)))]==left
assert X.ids[('run',('verify',('inleft',)))]==inleft
assert X.ids[('run',('verify',N.tok('outside')))]==outside
assert X.ids[('run',('verify',('empty',)))]==empty
assert X.ids[('r_findstate',)]==reject
# every actual selected scan, including all irrelevant source/scratch trits
h=hashlib.sha256(); rowcount=0
for s,a,w in product((seal,left,inleft,outside,empty),range(4),product(range(3),repeat=5)):
    r=X.row(s,a,w);o=w[2]
    expected=None
    if s==seal:expected=(left,2,0,1)
    elif s==left:expected=(inleft,2,1,1) if o==2 else (left,o,0,1)
    elif s==inleft:expected=(outside,o,1,2) if a==0 else (inleft,o,1,0)
    elif s==outside and a==3:expected=(empty,o,2,1)
    elif s==empty:expected=(X.q if o==2 else reject,o,1,1)
    if expected is not None:
        assert (r.dest,r.actions[2],r.actions[8],r.actions[5])==expected
        h.update(bytes(N.bits(r.dest,12)))
        for x in r.actions:h.update(bytes(N.bits(x,2)))
        rowcount+=1
raws=[v for l in range(7) for v in product((0,1),repeat=l)]
raws += [tuple(N.encode_formula(f)) for f in [[],[[]],[[(0,False)]],[[(0,True)]],[[(0,False),(0,True)]],[[(2,False)]],[[(1,True)],[(1,False)]],[[(3,True)],[(0,False)]]]]
runs=yes=no=steps=0
for raw in raws:
 for width in range(5):
  for w in product((0,1),repeat=width):
   for ip in sorted({0,len(raw)//2,len(raw)+1}):
    for oldend in (0,1,2):
      m=N.Machine(raw,5,X.q,X.row);m.s=seal;m.h=ip;m.head=[1,2,width+1,3,4]
      m.tapes=[{1:2},{2:1},{0:2,**{j+1:v for j,v in enumerate(w)},width+1:oldend},{3:1},{4:2}]
      m.step();assert m.s==left and m.head[2]==width and m.tapes[2][width+1]==2
      while m.s!=inleft:m.step();assert m.t<width+4
      assert m.head[2]==0 and m.h==ip
      while m.s!=outside:m.step();assert m.t<=width+ip+3
      assert m.h==1 and m.head[2]==0 and tuple(m.tapes[2].get(p+1,0) for p in range(width))==w
      assert m.tapes[2][0]==2 and m.tapes[2][width+1]==2
      while m.s not in (reject,X.q):m.step();assert m.t<1000
      ans=m.s==X.q;assert ans==N.raw_verify(raw,w),(raw,w,ans)
      runs+=1;yes+=ans;no+=not ans;steps+=m.t
print('actual Full selected verifier rows',rowcount,'row bytes digest',h.hexdigest())
print('prepared returned frames',runs,'YES',yes,'rejected',no,'actual native transitions',steps)
