# Actual time/description and capped-clock quantity controls, not a real
# Levin native execution or model-theoretic verification.
from itertools import product
n=0
for d in (32,64,128,256,512,1024,2048):
 for k in range(1,17):
  elapsed=d**k
  if elapsed<=2**(d+1):
   for f in (0,1,2,16,4096):
    assert elapsed<=(f+2)**(d+1)
    bits=(d+2)*(elapsed+1)+1
    assert bits<=(d+2)**(k+2)+1
    n+=1
print(n,'finite actual elapsed/cap numeric controls, no full deadline representation')
n=0
for m in (2,7,18,64,511,1024):
 for p,q in product(range(1,8),repeat=2):
  d=(m+2)**p-1;t=(m+2)**q-1
  assert (d+1)*(t+1)+1==(m+2)**(p+q)+1
  n+=1
print(n,'exact capped row multiplication controls')
