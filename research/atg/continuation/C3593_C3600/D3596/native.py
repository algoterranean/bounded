import sys
from itertools import product
sys.path.insert(0,'research/atg/continuation/C3529_C3536/D3532')
from native_indexed import indexed,qcut,decode,N
cnt={'chains':0,'rounds':0,'rows':0,'cells':0,'zero_x':0,'zero_r':0}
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
    if st==('round',0):
     initial=max(s-2,0);x=initial;cum=0
     for j in range(h):
      assert decode(h,M.s)==('round',j)
      u=0 if j%2==0 else 2;v=2-u
      old=[dict(t) for t in M.tapes];heads=M.head.copy();ip=M.h
      assert old[u].get(x+1)==2 and all(old[u].get(p)==1 for p in range(1,x+1))
      assert not any(old[v].values()) and heads[u]==1 and heads[v]==0 and heads[1]==1
      K,r=divmod(x,m);cnt['zero_x']+=int(x==0);cnt['zero_r']+=int(r==0)
      elapsed=3*x+3*K+5
      for _ in range(elapsed):M.step()
      assert decode(h,M.s)==(('round',j+1) if j+1<h else ('final',j)) and M.h==ip
      expect=heads.copy();expect[u]=0;expect[v]=1;assert M.head==expect
      old[u]={};old[v]={0:2,**{p:1 for p in range(1,K+1)},K+1:2}
      for lane in range(5):
       for p in set(old[lane])|set(M.tapes[lane]):
        assert old[lane].get(p,0)==M.tapes[lane].get(p,0)
        cnt['cells']+=1
      cnt['rounds']+=1;cnt['rows']+=elapsed;cum+=elapsed;x=K
     assert x==initial//(m**h) and cum<=9*initial+5*h
     assert (x==0)==(s<=(m**h)+1)
     cnt['chains']+=1;continue
    M.step()
   assert (M.s==q)==(s<=B+1)
print('D3596 full exponent-stage exact controls',cnt)
