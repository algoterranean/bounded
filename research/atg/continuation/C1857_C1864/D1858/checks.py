from itertools import permutations, product
from random import Random
from fractions import Fraction

rng = Random(1858)

# Hidden marker: actual adaptive selector may consult an arbitrary frozen side
# table. Only one variable oracle block is unfrozen.
marker_checks = 0
for N in range(2, 21):
    for q in range(N):
        for _ in range(5):
            side = [rng.randrange(N) for _ in range(N)]
            def run(y):
                s = 0
                for j in range(q):
                    x = side[(s+j)%N]
                    if x == y: return x
                    s = (s+x+1)%N
                return side[(s+q)%N]
            assert sum(run(y)==y for y in range(N)) <= min(q+1,N)
            marker_checks += N

# A deterministic branch transcript conditioned on all noncurrent query bits.
# Tree generated with repeated current-bit and arbitrary frozen side-bit queries.
def tree(depth):
    if not depth: return bool(rng.randrange(2))
    return (rng.randrange(6),tree(depth-1),tree(depth-1))
def run(t, bits):
    if isinstance(t,bool): return t
    v,l,r=t
    return run(r if bits[v] else l,bits)
def paths(t, side):
    if isinstance(t,bool): return [()] if t else []
    v,l,r=t
    if v>=3: return paths(r if side[v-3] else l, side)
    return [((v,False),)+p for p in paths(l,side)]+[((v,True),)+p for p in paths(r,side)]
dnf_checks = 0
for _ in range(100):
    t=tree(rng.randrange(1,6))
    for side in product((False,True),repeat=3):
        ps=paths(t,side)
        for cur in product((False,True),repeat=3):
            dnf=any(all(cur[v]==b for v,b in p) for p in ps)
            assert dnf==run(t,cur+side)
            dnf_checks+=1

# Forward permutation inversion: verify exact bound over all random permutations
# with adaptive query choices based on previous genuine full responses.
perm_checks=0
for N in range(2,7):
  for q in range(N):
    for y in range(N):
      count=0
      for perm in permutations(range(N)):
        def invert():
          seen=[]
          s=y
          for j in range(q):
            x=(s+j)%N
            seen.append(x)
            if perm[x]==y: return x
            s=(x+perm[x]+1)%N
          # final guess may be new, as in the proof
          return (s+q)%N
        count+=perm[invert()]==y
        perm_checks+=1
      from math import factorial
      assert Fraction(count,factorial(N)) <= Fraction(q+1,N)

print('hidden marker transcript cases:', marker_checks)
print('adaptive decision tree / accepting DNF cases:', dnf_checks)
print('adaptive random forward permutation cases:', perm_checks)
