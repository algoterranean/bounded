from itertools import product

def stabilize(V,n):
 s=0; steps=0
 while True:
  out=s|V[s]
  if out==s:break
  assert out&s==s
  s=out;steps+=1
  assert steps<=n
 assert s|V[s]==s
 return s,steps
for V in product(range(4),repeat=4):stabilize(V,2)
print('exhaustive two-bit maps',4**4)
for k in range(1024):
 V=[((k*137+i*79)^(k>>2)^(i<<3))&15 for i in range(16)]
 stabilize(V,4)
print('four-bit maps',1024)
# deterministic adaptive reveal; the hidden-coordinate simulation aborts iff queried.
def proc(x,secret,hidden=None):
 seen=[];state=x
 for k in range(4):
  j=(state+k)%4
  if j==hidden:return None
  seen.append(j);state=(state*3+secret[j]+k)%16
 return seen,state
checks=0
for secret in product(range(4),repeat=4):
 for x in range(4):
  real=proc(x,secret)
  for j in range(4):
   sim=proc(x,secret,j)
   assert (sim is None)==(j in real[0])
   if sim is not None:assert real==sim
   checks+=1
print('hidden-coordinate adaptive comparisons',checks)
