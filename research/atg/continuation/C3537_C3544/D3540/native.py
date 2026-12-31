import sys
from itertools import product
sys.path.insert(0,'research/atg/continuation/C3529_C3536/D3532')
from native_indexed import indexed,qcut,decode,N
counts={'rounds':0,'data':0,'block':0,'back':0,'partial':0,'wipe':0,'destrew':0,'initials':0}
def support(t):return {i:v for i,v in t.items() if v}
def mark(x):return {0:2,**{i:1 for i in range(1,x+1)},x+1:2}
for h in range(1,5):
 q=qcut(h)
 rows=[indexed(h,z,a,w) for z in range(q) for a,w in product(range(4),product(range(3),repeat=5))]
 for n in range(7):
  F=tuple(i%2 for i in range(n));m=n+2;B=m**h
  ns=sorted(set(list(range(1,min(B+4,20)))+[max(1,B-1),B,B+1,B+2,B+3]))
  for s in ns:
   M=N.Machine(F,5,q,lambda z,a,w:rows[N.scan_index(z,a,w)])
   stage={0:2,**{j:1 for j in range(1,s+1)},s+1:2,s+2:1,s+4:2}
   M.tapes[4]=stage.copy();M.head[4]=s+1
   x=max(s-2,0);roundstart=None;expected_j=0
   while M.s<q:
    st=decode(h,M.s);k=st[0];w=tuple(t.get(p,0) for p,t in zip(M.head,M.tapes))
    if k in ('round','final'):
     if roundstart is not None:
      jj,t0,x0=roundstart
      assert M.t-t0==3*x0+3*(x0//m)+5
      assert st[1]==jj+1 if k=='round' else jj+1==h
      x=x0//m
      old=0 if jj%2==0 else 2;new=2-old
      assert not support(M.tapes[old]) and M.head[old]==0
      assert support(M.tapes[new])==mark(x) and M.head[new]==1
      assert support(M.tapes[1])==mark(m) and M.head[1]==1
      assert M.h==0 and M.head[4]==s+1 and support(M.tapes[4])==stage
      counts['rounds']+=1
     if k=='round':
      jj=st[1];old=0 if jj%2==0 else 2;new=2-old
      assert jj==expected_j;expected_j+=1
      assert support(M.tapes[old])==mark(x) and M.head[old]==1
      assert not support(M.tapes[new]) and M.head[new]==0
      assert support(M.tapes[1])==mark(m) and M.head[1]==1
      roundstart=(jj,M.t,x)
      counts['initials']+=1
    if k=='divide':
     jj=st[1];old=0 if jj%2==0 else 2;new=2-old
     if w[1]==2:counts['block']+=1
     elif w[old]!=2:
      counts['data']+=1
      assert w[old]==w[1]==1
      oldH=M.head.copy();oldInput=M.h;oldstate=M.s
      row=rows[N.scan_index(M.s,N.read_input(F,M.h),w)]
      assert row.dest==oldstate and row.actions[:5]==w
      assert row.actions[6+old]==2 and row.actions[7]==2
      M.step()
      assert M.s==oldstate and M.h==oldInput
      assert M.head==[p+(j in (old,1)) for j,p in enumerate(oldH)]
      continue
    if k=='blockback':counts['back']+=1
    if k=='partialback':counts['partial']+=1
    if k=='wipe':counts['wipe']+=1
    if k=='rewdest':counts['destrew']+=1
    M.step()
   assert expected_j==h
   assert (M.s==q)==(s<=B+1)
print('D3540 literal per-round controls',counts)
