from itertools import product
import random
rng=random.Random(1459)
n=0
for _ in range(500):
 r=rng.randint(1,4); Ks=[rng.randint(1,4) for _ in range(r)]
 # finite semantic fixture truth represented by parity of word
 queries={}
 def visit(path,prev):
  i=len(path)
  if i==r:return
  for k in range(Ks[i]):
   p=path+(k,)
   bits=''.join(map(str,prev))
   raw=''.join(rng.choice('01') for _ in range(rng.randint(0,8)))
   queries[p]=raw
   visit(p,prev+(raw.count('1')%2,))
 visit((),())
 T={w for w in queries.values() if w.count('1')%2}
 pref={w[:i] for w in T for i in range(1,len(w)+1)}
 H=sum(__import__('math').prod(Ks[:i]) for i in range(1,r+1)); L=max(map(len,queries.values()))
 assert len(queries)==H and len(pref)<=L*H
 # exact trie semantics on all virtual queries
 for w in queries.values():
  at=''
  for c in w:
   at=at+c if at is not None and at+c in pref else None
  assert (at in T)==(w.count('1')%2==1)
 n+=1
print(n,'finite tree/state-budget controls')
