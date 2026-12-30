from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify
def width(F):return max((i+1 for c in F for i,s in c),default=0)
def disj(F,G):
    j=max(width(F),width(G))
    return [[(j,True)]+c for c in F]+[[(j,False)]+c for c in G]+[[(j,True),(j,False)]],j
Flist=[[],[[(0,True)]],[[(0,True)],[(0,False)]],[[(0,False),(1,True)]]]
Glist=[[[]],[[(0,True)],[(0,False)]],[[(2,False)],[(2,True)]]]
lift=proj=no=0
for F in Flist:
  for G in Glist:
    H,j=disj(F,G);fr=encode_formula(F);gr=encode_formula(G);hr=encode_formula(H)
    for a in product((0,1),repeat=width(F)):
        b=a+(0,)*(j-len(a))+(0,)
        assert raw_verify(hr,b)==raw_verify(fr,a);lift+=1
        if not raw_verify(hr,b):assert not raw_verify(fr,a);no+=1
    for a in product((0,1),repeat=j+1):
        assert not raw_verify(gr,a[:width(G)])
        if raw_verify(hr,a):assert raw_verify(fr,a[:width(F)]);proj+=1
print(f'PASS {lift} actual selector lifts, {proj} projected positives, {no} submitted-NO transfer cases')
