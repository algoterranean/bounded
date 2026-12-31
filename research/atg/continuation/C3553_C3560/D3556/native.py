import sys
from itertools import product
sys.path.insert(0,'research/atg/continuation/C3529_C3536/D3532')
from native_indexed import indexed,qcut,decode,N
counts={'full':0,'simultaneous':0,'short':0,'partial_exit':0,'wipe_exit':0,'rewdest_exit':0}
for h in range(1,5):
 q=qcut(h)
 rows=[indexed(h,z,a,w)for z in range(q)for a,w in product(range(4),product(range(3),repeat=5))]
 row=lambda z,a,w:rows[N.scan_index(z,a,w)]
 for n in range(7):
  F=tuple(i%2 for i in range(n));B=(n+2)**h
  ns=sorted(set(list(range(1,min(B+4,20)))+[max(1,B-1),B,B+1,B+2,B+3]))
  for s in ns:
   M=N.Machine(F,5,q,row)
   M.tapes[4]={0:2,**{p:1 for p in range(1,s+1)},s+1:2,s+2:1,s+4:2};M.head[4]=s+1
   while M.s<q:
    st=decode(h,M.s);k=st[0]
    if k in ('divide','partialback','wipe','rewdest'):
     j=st[1];u=0 if j%2==0 else 2;v=2-u
     w=tuple(t.get(p,0) for p,t in zip(M.head,M.tapes));H=M.head.copy();ip=M.h
     A=list(w);moves=[1]*5;D=None;branch=None
     if k=='divide' and w[1]==2:
      branch='full';counts['simultaneous']+=int(w[u]==2);A[v]=1;moves[v]=2;moves[1]=0;D=('blockback',j)
     elif k=='divide' and w[u]==2:
      assert w[1]==1
      branch='short';A[v]=2;moves[v]=0;moves[1]=0;D=('partialback',j)
     elif k=='partialback' and w[1]==2:
      branch='partial_exit';assert H[1]==0 and w[u]==2;A[u]=0;moves[u]=0;moves[1]=2;D=('wipe',j)
     elif k=='wipe' and w[u]==2:
      branch='wipe_exit';assert H[u]==0;A[u]=0;D=('rewdest',j)
     elif k=='rewdest' and w[v]==2:
      branch='rewdest_exit';assert H[v]==0;moves[v]=2;D=('round',j+1) if j+1<h else ('final',j)
     if branch:
      r=row(M.s,N.read_input(F,M.h),w)
      assert r.actions==tuple(A)+(1,)+tuple(moves) and decode(h,r.dest)==D
      M.step()
      assert decode(h,M.s)==D and M.h==ip and M.head==[max(0,z+d-1)for z,d in zip(H,moves)]
      assert all(M.tapes[p].get(H[p],0)==A[p] for p in range(5))
      if branch=='wipe_exit':assert M.head[u]==0 and not any(M.tapes[u].values())
      counts[branch]+=1;continue
    M.step()
   assert (M.s==q)==(s<=B+1)
print('D3556 exact selected marker controls',counts)
