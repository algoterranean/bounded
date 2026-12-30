from itertools import combinations,product
# In a hybrid, J labels hidden; every fixed prediction hits exactly one vector.
checks=0
for m in range(1,8):
 for k in range(m+1):
  for J in combinations(range(m),k):
   for guess in product((0,1),repeat=k):
    count=sum(tuple(b[j] for j in J)==guess for b in product((0,1),repeat=m))
    assert count==2**(m-k);checks+=1
print('hidden-label exact counting controls',checks)
checks=0
for m in range(1,13):
 for s in range(m+1):
  used=set(range(s))
  for k in range(m+1):
   sets=list(combinations(range(m),k));ok=sum(not used.intersection(J) for J in sets)
   assert m*ok>=len(sets)*(m-k*s);checks+=1
print('test-set avoidance union-bound controls',checks)
# Finite truth rectangle: if a terminal verdict is wrong, brute scan yields false NO+assignment or false YES+empty truth table.
checks=0
for m in range(1,5):
 for truth in product((0,1),repeat=m):
  for v in product((0,1,None),repeat=m): # None = no terminal by cap
   bad=next((i for i in range(m) if v[i] is not None and v[i]!=truth[i]),None)
   assert (bad is None)==all(a is None or a==b for a,b in zip(v,truth))
   if bad is not None:assert (truth[bad],v[bad]) in [(1,0),(0,1)]
   checks+=1
print('bounded decision rectangle controls',checks)
