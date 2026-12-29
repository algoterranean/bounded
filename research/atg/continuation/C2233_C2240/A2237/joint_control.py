from itertools import combinations
R={0,1,2,4,8,12};S1={0,1,2};S2={4,8,12}
def cover(S,ds):return {s^d for s in S for d in ds}
for S in (S1,S2):
 for h in range(3):
  for ds in combinations(range(16),h):
   assert h+len(R-cover(S,ds))>2
assert S1|S2==R
print('joint strict two-source shift-cover example verified; 274 single-source choices rejected')
