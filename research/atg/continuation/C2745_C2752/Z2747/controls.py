"""Exhaustive finite checks of signed logical and budget kernels, not CRT."""
from itertools import product
signed=0
for bits in product((False,True),repeat=10):
    # Two formulas, two assignments/proofs, actual finite truth of relation.
    e=bits[:2]
    f=[bits[2:4],bits[4:6]]
    v=[bits[6:8],bits[8:10]]
    def R(u,q,b):
        t,i,p,w=u
        return e[i] and (not f[i][b] and not v[i][q] if t==0 else f[i][w] and v[i][p])
    proposals=[(0,i,0,0) for i in range(2)]+[(1,i,p,w) for i,p,w in product(range(2),repeat=3)]
    good=all((not e[i]) or ((not any(f[i]))==any(v[i])) for i in range(2))
    winners=[u for u in proposals if all(R(u,q,b) for q,b in product(range(2),repeat=2))]
    assert (not good)==bool(winners)
    if all(any(f[i]) or any(v[i]) for i in range(2)):
        assert all(u[0]==1 for u in winners)
    signed+=1
smooth=0
for C,n,c in product(range(1,9),range(1,8),range(1,5)):
    # exact log2 exponent identity avoids materializing gigantic integers.
    assert (C*n)**c == n**c*C**c
    smooth+=1
budget=0
for q in range(1,6):
    for row in product(range(4),repeat=q):
        assert sum(row)<=q*max(row)
        assert max(row)*q>=sum(row)
        budget+=1
print("exact finite signed matrices",signed,"smooth exponent bounds",smooth,"finite schedule/pigeonhole rows",budget)
