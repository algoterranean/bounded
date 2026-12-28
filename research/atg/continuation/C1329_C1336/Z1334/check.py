#!/usr/bin/env python3
from itertools import product
# Small model of threshold extraction and nested menu coverage:
# each fixed clock level k has finitely many exceptions for i<=k.
n=8
counts=0
for tails in product(range(1,5),repeat=5):
    M=[0]
    for k,t in enumerate(tails,1):
        M.append(max(M[-1]+1,k,t))
    for m in range(M[1],M[-1]+n):
        k=max(i for i in range(1,6) if M[i]<=m)
        assert m>=M[k] and k<=m
        for i in range(1,k+1):
            # All consumers on chosen row have ceased by its threshold.
            assert m>=tails[k-1]
            counts+=1
# All small hull challenge candidates are seen; any witnessed NO requires
# candidate outside small hull. Hard anchor has no valid large-hull word.
menus=failures=0
for small,large,valid in product(range(8),repeat=3):
    if small&~large: continue
    menu=small
    yes=bool(menu&valid)
    for w in range(3):
        if not (large>>w&1): continue
        if not yes and (valid>>w&1):
            assert not (small>>w&1)
            failures+=1
        if small>>w&1:
            assert yes or not (valid>>w&1)
        menus+=1
print(f'{counts} diagonal-threshold controls; {menus} nested-hull controls; {failures} permitted outside-small-hull failure controls')
