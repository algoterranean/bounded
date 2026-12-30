from random import Random
from itertools import product
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
rng=Random(14472)

def HNF(rows,w):
    return hermite_normal_form(Matrix(rows).T) if rows else Matrix.zeros(w,0)
def compress(rows,w):
    keep=[]; h=HNF([],w)
    for label,v in rows:
        h2=HNF([u for _,u in keep]+[v],w)
        if h2!=h: keep.append((label,v));h=h2
    return keep

def mult(row,A):return [sum(a*A[i][j] for i,a in enumerate(row)) for j in range(len(A[0]))]
count=0; layer_count=0; label_count=0
for _ in range(90):
    m=rng.randrange(1,7); w=rng.randrange(1,5); k=rng.randrange(1,5)
    a=[rng.randrange(-4,5) for _ in range(w)]
    mat=lambda n,m:[[rng.randrange(-4,5) for _ in range(m)] for _ in range(n)]
    steps=[(mat(w,w),mat(w,w)) for _ in range(m)]
    B=mat(w,k)
    keep=[((),a)]; full=[((),a)]
    for A in steps:
        trans=lambda rows:[(x+(b,),mult(v,A[b])) for x,v in rows for b in (0,1)]
        keep=compress(trans(keep),w);full=trans(full)
        assert HNF([v for _,v in keep],w)==HNF([v for _,v in full],w);layer_count+=1
        lookup=dict(full)
        assert all(lookup[x]==v for x,v in keep);label_count+=len(keep)
    keep=compress([(x,mult(v,B)) for x,v in keep],k)
    full=[(x,mult(v,B)) for x,v in full]
    assert HNF([v for _,v in keep],k)==HNF([v for _,v in full],k);count+=1
    assert all(dict(full)[x]==v for x,v in keep); label_count+=len(keep)
# Actual lattice torsion: integer span of [2,1],[6,1] contains neither e2 nor
# [0,2], despite rational span. Adding actual [3,1] clears obstruction.
base=[((),[2,1]),((0,),[6,1])]
assert HNF([v for _,v in base]+[[0,1]],2)!=HNF([v for _,v in base],2)
clear=base+[((1,),[3,1])]
assert HNF([v for _,v in clear]+[[0,1]],2)==HNF([v for _,v in clear],2)
print(f'{count} exact integer evaluation lattices, {layer_count} layer lattice comparisons, {label_count} genuine row labels, 2 torsion controls')
