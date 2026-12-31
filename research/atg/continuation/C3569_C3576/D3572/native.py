import sys
from itertools import product
sys.path.insert(0,'research/atg/continuation/C3529_C3536/D3532')
from native_indexed import indexed,qcut,decode,N
cnt={'blocks':0,'rows':0,'simultaneous':0,'cells':0}
for h in range(1,5):
 q=qcut(h)
 rows=[indexed(h,z,a,w)for z in range(q)for a,w in product(range(4),product(range(3),repeat=5))]
 row=lambda z,a,w:rows[N.scan_index(z,a,w)]
 for n in range(7):
  F=tuple(i%2 for i in range(n));B=(n+2)**h;m=n+2
  ns=sorted(set(list(range(1,min(B+4,20)))+[max(1,B-1),B,B+1,B+2,B+3]))
  for s in ns:
   M=N.Machine(F,5,q,row)
   M.tapes[4]={0:2,**{p:1 for p in range(1,s+1)},s+1:2,s+2:1,s+4:2};M.head[4]=s+1
   while M.s<q:
    st=decode(h,M.s)
    if st[0]=='divide' and M.head[1]==1:
     j=st[1];u=0 if j%2==0 else 2;v=2-u
     if all(M.tapes[u].get(M.head[u]+p,0)==1 for p in range(m)):
      old=[dict(t) for t in M.tapes];heads=M.head.copy();ip=M.h
      cnt['simultaneous']+=int(old[u].get(heads[u]+m)==2)
      for k in range(2*m+2):M.step()
      assert decode(h,M.s)==st and M.h==ip
      expect=heads.copy();expect[u]+=m;expect[v]+=1;assert M.head==expect
      old[v][heads[v]]=1
      for lane in range(5):
       for p in set(old[lane])|set(M.tapes[lane]):
        assert old[lane].get(p,0)==M.tapes[lane].get(p,0)
        cnt['cells']+=1
      cnt['blocks']+=1;cnt['rows']+=2*m+2;continue
    M.step()
   assert (M.s==q)==(s<=B+1)
print('D3572 full block exact snapshot controls',cnt)
