"""Finite component checks on loop 3 (not independence proof)."""
# results/L/cycle248.md block 0
from itertools import combinations
from math import comb
checks=0
for n in range(1,7):
    universe=range(n)
    for r in range(n+1):
        for S in combinations(universe,r):
            for k in range(max(1,r),n+1):
                cap=k
                while cap>0:
                    lists=list(combinations(S,cap))
                    assert len(lists)<=1
                    if lists:
                        assert len(lists)==1 and cap==r
                        assert set(lists[0])==set(S)
                        break
                    assert r<cap
                    cap-=1
                    checks+=1
                for j in range(r+1):
                    assert len(list(combinations(S,j)))==comb(r,j)
                for j in range(1,r+1):
                    for A,B in combinations(list(combinations(S,j)),2):
                        assert len(set(A)|set(B))>=j+1
print("L248",checks)
