"""Actual original finite verifier table: legal formulas, arbitrary candidate widths,
first failure (width or false clause), exact paid phase chronology."""
from pathlib import Path
from itertools import product
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full();N=full.N;q=K.q
carry=K.ids[('fb',('carry',))]
outside=K.ids[('fb',('verify',N.tok('outside',cap=0,seen=0)))]
rng=random.Random(3490)
counts=dict(YES=0,short=0,miss=0,oversize=0);rows=0;prior=0;inner=0
for nam in range(1,13):
 for cc in (1,2,5,9):
  for width in range(nam+3):
   for mode in ('random','late-short','late-miss','all'):
    for rep in range(4):
     w=tuple(rng.randrange(2)for _ in range(width))
     C=[]
     for j in range(cc):
      dom=max(1,min(nam,width))
      if mode=='random':
       c=[(rng.randrange(nam),rng.randrange(2))for _ in range(rng.randrange(6))]
      else:
       v=rng.randrange(dom);p=w[v] if width else 0
       c=[(v,p)]+[(rng.randrange(dom),rng.randrange(2))for _ in range(rng.randrange(5))]
       if mode=='late-short' and j==cc-1:c.append((max(width,nam-1),0))
       if mode=='late-miss' and j==cc-1:c=[(v,1-p)]
       if mode=='all' and j==cc-1 and 1<=width<=nam:c.append((width-1,w[-1]))
      C.append(c)
     F=N.encode_formula(C);m=len(F)//3
     M=N.Machine(F,5,q,K.row);M.s=outside;M.h=1
     cells={0:2,**{j+1:x for j,x in enumerate(w)},width+1:2};M.tapes[2]=cells.copy()
     t=0;expected=0;mx=-1;reason=None;ip=None
     for j,c in enumerate(C):
      L=2+sum(v+3 for v,_ in c);pos=t+1;ell=3
      for k,(v,p) in enumerate(c):
       if v>=width:
        expected+=ell+4*width+10
        ip=3*(pos+2+width)+3 # last bit of failing triple
        reason='short';prior+=j;inner+=k;break
       mx=max(mx,v);ell+=4*(v+3);pos+=v+3
      if reason:break
      expected+=4*L-2
      if not any(w[v]==p for v,p in c):
       ip=3*(t+L-1)+3;reason='miss';prior+=j;break
      t+=L
     if reason is None:
      reason='YES' if mx+1==width else 'oversize';expected+=1;ip=3*m+1
     while M.s not in (carry,q):
      assert M.t<=10*m+1
      M.step()
     assert M.t==expected and M.t<=10*m+1 and M.h==ip
     assert M.tapes[2]==cells and (M.s==q)==(reason=='YES')==N.raw_verify(F,w)
     assert M.head[2]==(0 if reason=='YES' else 1)
     counts[reason]+=1;rows+=M.t
print('actual arbitrary-width legal candidate phase:',sum(counts.values()),'cases',counts,rows,'physical rows')
print('successful preceding clauses before reject:',prior,'in-range preceding literals before short:',inner)
