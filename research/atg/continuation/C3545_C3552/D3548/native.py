import sys
from itertools import product
sys.path.insert(0,'research/atg/continuation/C3529_C3536/D3532')
from native_indexed import indexed,qcut,decode,N
def support(t):return {i:v for i,v in t.items() if v}
def marker(x):return {0:2,**{i:1 for i in range(1,x+1)},x+1:2}
spans={'blockback':0,'partialback':0,'wipe':0,'rewdest':0}
steps={k:0 for k in spans}
for h in range(1,5):
 q=qcut(h)
 rows=[indexed(h,z,a,w) for z in range(q) for a,w in product(range(4),product(range(3),repeat=5))]
 row=lambda z,a,w:rows[N.scan_index(z,a,w)]
 for n in range(7):
  F=tuple(i%2 for i in range(n));m=n+2;B=m**h
  ns=sorted(set(list(range(1,min(B+4,20)))+[max(1,B-1),B,B+1,B+2,B+3]))
  for s in ns:
   M=N.Machine(F,5,q,row)
   stage={0:2,**{j:1 for j in range(1,s+1)},s+1:2,s+2:1,s+4:2}
   M.tapes[4]=stage.copy();M.head[4]=s+1
   while M.s<q:
    st=decode(h,M.s);k=st[0]
    if k not in spans:M.step();continue
    j=st[1];src=0 if j%2==0 else 2;dst=2-src
    lane=1 if k in ('blockback','partialback') else src if k=='wipe' else dst
    old=M.head[lane];oldH=M.head.copy();oldInput=M.h;oldState=M.s;t0=M.t
    oldTape=support(M.tapes[lane])
    if k=='blockback':assert old==m and oldTape==marker(m)
    elif k=='partialback':assert 0<=old<m and oldTape==marker(m)
    elif k=='wipe':assert oldTape=={0:2,**{i:1 for i in range(1,old+1)}}
    else:assert oldTape==marker(old)
    while M.s==oldState:
     w=tuple(t.get(p,0)for p,t in zip(M.head,M.tapes));r=row(M.s,N.read_input(F,M.h),w)
     if M.head[lane]>0:
      assert w[lane]==1
      assert all(r.actions[t]==w[t] for t in range(5) if t!=lane)
      assert r.actions[lane]==(0 if k=='wipe' else 1) and r.actions[6+lane]==0
      assert all(r.actions[6+t]==1 for t in range(5) if t!=lane) and r.actions[5]==1
     M.step()
    assert M.t-t0==old+1 and M.h==oldInput
    nxt=decode(h,M.s)
    if k=='blockback':
     assert nxt==('divide',j) and M.head==[1 if t==1 else p for t,p in enumerate(oldH)]
     assert support(M.tapes[1])==oldTape
    elif k=='partialback':
     assert nxt==('wipe',j) and M.head==[1 if t==1 else p-1 if t==src else p for t,p in enumerate(oldH)]
     assert support(M.tapes[1])==oldTape and M.tapes[src].get(oldH[src],0)==0
    elif k=='wipe':
     assert nxt==('rewdest',j) and M.head==[0 if t==src else p for t,p in enumerate(oldH)] and not support(M.tapes[src])
    else:
     assert nxt==(('round',j+1) if j+1<h else ('final',j))
     assert M.head==[1 if t==dst else p for t,p in enumerate(oldH)] and support(M.tapes[dst])==oldTape
    spans[k]+=1;steps[k]+=M.t-t0
   assert (M.s==q)==(s<=B+1) and support(M.tapes[4])==stage
print('D3548 exact physical backward spans',spans,'rows',steps)
