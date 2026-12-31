"""Actual integrated verifier clause-phase finite controls, not arbitrary PA proof."""
from pathlib import Path
from itertools import product
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full();N=full.N;q=K.q
rng=random.Random(3474)
cases=hits=miss=over=boundaries=steps=0
for width in range(1,13):
 for cc in (1,2,3,7,12):
  for mode in ('allhit','bad','oversize'):
   for rep in range(10):
    w=[rng.randrange(2)for _ in range(width)]
    C=[]
    for j in range(cc):
     domain=width if mode!='oversize' or width==1 else width-1
     v=rng.randrange(domain)
     clause=[(v,w[v])]+[(rng.randrange(domain),rng.randrange(2)) for _ in range(rng.randrange(6))]
     if mode=='bad' and j==cc//2:
      clause=[(v,1-w[v])]+[(u,1-w[u]) for u in [rng.randrange(domain)for _ in range(rng.randrange(4))]]
     if mode=='allhit' and j==cc-1:clause.append((width-1,w[-1]))
     if mode=='oversize' and width==1:clause=[]
     C.append(clause)
    raw=N.encode_formula(C);m=len(raw)//3
    cells={0:2,**{j+1:x for j,x in enumerate(w)},width+1:2}
    M=N.Machine(raw,5,q,K.row);M.s=K.ids[('fb',('verify',N.tok('outside',cap=0,seen=0)))];M.h=1;M.tapes[2]=cells.copy()
    t=0;cap=False;allhit=True
    for j,clause in enumerate(C):
     L=2+sum(v+3 for v,_ in clause)
     assert M.h==3*t+1 and M.t<=10*t and M.tapes[2]==cells and M.head[2]==0
     assert K.states[M.s]==('fb',('verify',N.tok('outside',cap=int(cap),seen=int(j>0))))
     boundaries+=1
     hit=any(w[v]==p for v,p in clause);cap|=any(v+1==width for v,_ in clause)
     before=M.t
     for _ in range(4*L-2):M.step()
     assert M.t-before==4*L-2 and M.tapes[2]==cells
     if not hit:
      assert K.states[M.s]==('fb',('carry',)) and M.head[2]==1
      allhit=False;miss+=1;break
     t+=L
     assert M.h==3*t+1 and M.head[2]==0
    if allhit:
     assert t==m and M.t<=10*m
     M.step()
     assert M.t<=10*m+1 and M.tapes[2]==cells
     if cap:assert M.s==q;hits+=1
     else:assert K.states[M.s]==('fb',('carry',));over+=1
    steps+=M.t;cases+=1
print('actual integrated clause phase',cases,'cases',boundaries,'boundaries',steps,'physical steps',hits,'YES',miss,'clause misses',over,'oversize rejected')
