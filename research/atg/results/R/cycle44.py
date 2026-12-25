"""Three-bit polar certificate and third derivative controls for R44."""
from itertools import combinations, product

def subspaces():
    spaces={frozenset([0])}
    for i in range(1,8):
        spaces |= {V | frozenset(x^i for x in V) for V in spaces}
    return spaces

def polar(k,x,y):
    return sum(((k>>h)&1)*(((x>>i)&(y>>j)&1)^((x>>j)&(y>>i)&1))
               for h,(i,j) in enumerate(combinations(range(3),2)))%2

def radical(k,V):
    return frozenset(x for x in V if not any(polar(k,x,y) for y in V))

def codim(V):
    return 4-len(V).bit_length()

spaces=subspaces()
count=0
for ks in product(range(8), repeat=3):
    optimum=min(codim(V) for V in spaces if all(radical(k,V)==V for k in ks))
    W=frozenset(range(8))
    for k in ks:
        W=radical(k,W)
    assert optimum<=codim(W)<=2*optimum
    count+=1
for mask in range(256):
    f=[(mask>>j)&1 for j in range(8)]
    expected=f[0]^f[1]^f[2]^f[3]^f[4]^f[5]^f[6]
    assert (expected!=f[7])==bool(sum(f)%2)
print("R44 polar and cube",count,256)

