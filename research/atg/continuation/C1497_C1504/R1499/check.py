from itertools import product
# At each stage external branch chooses arbitrary metadata value, then code chooses reveal index from state.
def tree(x,secret,hidden=None,r=3):
 nodes=[((),(),x)]
 out=[nodes[0]]
 for k in range(r):
  new=[]
  for choices,seen,state in nodes:
   for a in range(3):
    j=(state+a+k)%len(secret)
    if j==hidden:continue
    node=(choices+(a,),seen+(j,),(state*3+a+secret[j]+k)%17)
    new.append(node)
  out.extend(new);nodes=new
 return set(out)
checks=0
for secret in product(range(3),repeat=3):
 for x in range(3):
  orig=tree(x,secret)
  for j in range(3):
   got=tree(x,secret,j)
   assert got=={v for v in orig if j not in v[1]}
   checks+=1
print('adaptive branch hidden-index controls',checks)
# Each bit mask config of available successor edges in binary depth-3 tree.
# Verify a maximal incomplete path has no outgoing passing candidate.
checks=0
for mask in range(1<<14):
 paths=[0]; reachable={0}
 while paths:
  a=paths.pop()
  for b in (2*a+1,2*a+2):
   if b<15 and mask>>(b-1)&1:
    paths.append(b);reachable.add(b)
 deepest=max(reachable,key=lambda x:(x+1).bit_length())
 if deepest<7:
  assert all(not(mask>>(b-1)&1) for b in (2*deepest+1,2*deepest+2))
 checks+=1
print('maximal prefix controls',checks)
for m in range(2,6):
 for k in range(1,7): assert len(list(product(range(m),repeat=k)))==m**k
print('Cartesian growth controls',24)
