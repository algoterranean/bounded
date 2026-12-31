"""Native control: stage-cap cutoff is not an exact raw elapsed-time cutoff."""
import sys
sys.path.insert(0,'research/atg/continuation/C3529_C3536/D3532')
from native_indexed import N,FO,qcut,indexed
O=FO.Full()
def stage_rows(h):
 qO=O.q;q=qO+qcut(h)
 init2=O.ids[('init2',)];fbefore=O.ids[('f_before',)];fb=O.ids[('fb',FO.B.START)]
 def row(z,a,w):
  if z<qO:
   R=O.row(z,a,w);d=R.dest
   if z==init2 or (z==fbefore and w[4]==2):
    assert d==fb;d=qO
   elif d>=qO:d=q+(d==qO+1)
  else:
   R=indexed(h,z-qO,a,w)
   d=fb if R.dest==qcut(h) else q+1 if R.dest==qcut(h)+1 else qO+R.dest
  return N.Row(d,R.actions)
 return q,row
h=1;q,row=stage_rows(h)
mismatch=0
for F in [(),N.encode_formula([[(0,0)]]),N.encode_formula([[(0,1)]]),N.encode_formula([[]])]:
 orig=N.Machine(F,5,O.q,O.row);orig.run(10000)
 capped=N.Machine(F,5,q,row);capped.run(10000)
 assert capped.s>=q
 B=(len(F)+2)**h
 timely=orig.s==O.q and orig.t<=B
 yes=capped.s==q
 assert not timely or yes
 if yes and not timely:mismatch+=1
 print("n",len(F),"B",B,"original",("YES" if orig.s==O.q else "NO" if orig.s==O.q+1 else "LIVE"),"time",orig.t,"stage cap",yes,"time",capped.t,"late yes",yes and not timely)
assert mismatch>=1
print("exact raw sign interface false for this actual stage cutoff, late YES controls",mismatch)
