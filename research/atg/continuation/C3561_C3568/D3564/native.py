import sys
from itertools import product
sys.path.insert(0,'research/atg/continuation/C3529_C3536/D3532')
from native_indexed import indexed,encode,N
counts={'input':0,'lanes':0,'data_dst':0}
for h in range(1,8):
 for j in range(h):
  src=0 if j%2==0 else 2;dst=2-src
  phases=[('round',{src,1,3,4}),('divide',{3,4}),('blockback',{src,dst,3,4}),('partialback',{dst,3,4}),('wipe',{1,dst,3,4}),('rewdest',{src,1,3,4})]
  for name,echo in phases:
   z=encode(h,(name,j))
   for a,w in product(range(4),product(range(3),repeat=5)):
    row=indexed(h,z,a,w);assert row.actions[5]==1;counts['input']+=1
    for u in echo:
     assert row.actions[u]==w[u] and row.actions[6+u]==1;counts['lanes']+=1
    if name=='divide' and w[1]==1 and w[src]==1:
     assert row.actions[dst]==w[dst] and row.actions[6+dst]==1;counts['data_dst']+=1
print('D3564 exact finite round echo law controls',counts)
