from itertools import combinations,product
# every relation on 3-bit witnesses, reconstruct sorted complete list by unique k-list bit queries
words=list(product((0,1),repeat=3));checks=0
for mask in range(256):
 W=[w for j,w in enumerate(words) if mask>>j&1]
 k=max(j for j in range(9) if len(W)>=j)
 lists=list(combinations(W,k));assert len(lists)==1
 flat=tuple(b for w in lists[0] for b in w)
 got=tuple(int(any(tuple(b for w in Z for b in w)[j] for Z in lists)) for j in range(3*k))
 assert got==flat;checks+=1
print('bounded-ambiguity exact-list controls',checks)
# arbitrary binary adaptive query tree: sound YES/NO checks force unique path, even with proof ambiguity
checks=0
for depth in range(1,4):
 for answers in product((0,1),repeat=(1<<depth)-1):
  real=[];i=0
  for _ in range(depth):a=answers[i];real.append(a);i=2*i+1+a
  for proofmask in range(1<<depth):
   valid=[]
   for cand in product((0,1),repeat=depth):
    i=0;ok=True
    for j,a in enumerate(cand):
     if a!=answers[i] or (not a and not (proofmask>>j&1)):ok=False;break
     i=2*i+1+a
    if ok:valid.append(cand)
   assert not valid or valid==[tuple(real)]
   assert bool(valid)==all(a or proofmask>>j&1 for j,a in enumerate(real));checks+=1
print('certified adaptive transcript controls',checks)
# nested masks maintain earlier correctness
checks=0
for m0,m1,m2 in product(range(1,16),repeat=3):
 s0=m0;s1=s0&m1;s2=s1&m2
 for j in range(4):
  if s2>>j&1:assert s1>>j&1 and s0>>j&1
 checks+=1
print('nested finite mask controls',checks)
