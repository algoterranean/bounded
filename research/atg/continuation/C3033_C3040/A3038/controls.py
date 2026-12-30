"""Finite independent sanity controls for the demand relation only.
Not a simulation of the nonstandard historical source or independence.
"""
import itertools
R = [[{0,1},{1},{0,2}], [{0},{1,2},{0,1,2}]]
keys = [(i,x) for i,t in enumerate(R) for x in range(len(t))]
valid = set(itertools.product(*(sorted(R[i][x]) for i,x in keys)))
index = {k:j for j,k in enumerate(keys)}
triples = [(i,x,y) for i,x in keys for y in range(3)]
checks = realizable = 0
for ds in itertools.product(triples, repeat=3):
    legal = all(y in R[i][x] for i,x,y in ds)
    coherent = all((i,x)!=(j,z) or y==w for i,x,y in ds for j,z,w in ds)
    ext = [v for v in valid if all(v[index[i,x]]==y for i,x,y in ds)]
    assert bool(ext)==(legal and coherent)
    checks += 1; realizable += bool(ext)
nests = 0
for v in valid:
    s = lambda i,x:v[index[i,x]]
    for x in range(3):
        # Two repeated nested calls must agree; finite demand includes both
        # levels, and another independent selector may use that same input.
        a=s(0,x); b=s(1,a); c=s(0,b)
        ds=[(0,x,a),(1,a,b),(0,b,c),(0,x,a)]
        ext=[w for w in valid if all(w[index[i,z]]==y for i,z,y in ds)]
        assert ext and all(w[index[0,w[index[1,w[index[0,x]]]]]]==c for w in ext)
        nests += 1
print(f"{checks} finite demand lists, {realizable} realizable, {nests} nested repeated-call extensions")
