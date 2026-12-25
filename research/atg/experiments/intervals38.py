"""R38 online reset test. Checks only the counter recurrence."""
from itertools import product
from functools import lru_cache
cases=0
for h in range(1,5):
 for sizes in product(range(1,5),repeat=h):
  @lru_cache(None)
  def moves(a):
   return 1+max((moves(a[:e]+(x+1,)+(0,)*(h-e-1))
                 for e,x in enumerate(a) if x<sizes[e]),default=0)
  z=1
  for u in sizes:z*=u+1
  assert moves((0,)*h)==z
  cases+=1
print('R38 epoch counts',cases)
