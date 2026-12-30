"""Literal paid straight-line NAND codec and prefix generator controls."""
from itertools import product
from random import Random
from math import ceil
def pack(N,G,rows):
    w=(N+G).bit_length()
    return sum(a<<(w*(2*j+i)) for j,row in enumerate(rows) for i,a in enumerate(row))
def physical(N,G,code,x):
    w=(N+G).bit_length();mask=(1<<w)-1
    q=x% (1<<N)
    for j in range(G):
        a=(code>>(w*2*j))&mask
        b=(code>>(w*(2*j+1)))&mask
        v=1-(((q>>a)&1)*((q>>b)&1))
        q=(q+(v<<(N+j)))%(1<<(N+G))
    return (q>>(N+G-1))&1 if N+G else 0
def ref(N,rows,x):
    vals=[(x>>i)&1 for i in range(N)]
    for a,b in rows: vals.append(1-vals[a]*vals[b])
    return vals[-1] if vals else 0
def prefix(N,G,code,L):
    return sum(physical(N,G,code,j)<<j for j in range(L))
rng=Random(2626);tests=0
for N in range(1,9):
    for G in [1,2,4,8,16]:
        for _ in range(5):
            rows=[tuple(rng.randrange(N+j) for _ in range(2)) for j in range(G)]
            c=pack(N,G,rows)
            for x in range(min(2**N,60)):
                assert physical(N,G,c,x)==ref(N,rows,x)
                tests+=1
            L=min(2**N,N**2)
            assert prefix(N,G,c,L)==sum(ref(N,rows,j)<<j for j in range(L))
            assert c < 2**(2*G*(N+G).bit_length())
print(f'{tests} independent literal NAND evaluator comparisons; 200 prefix computations')
N,G,L=5,1,8
W=2*G*(N+G).bit_length()
image={prefix(N,G,c,L) for c in range(1<<W)}
missing=next(y for y in range(1<<L) if y not in image)
assert len(image) <=1<<W<1<<L
print('all fixed-width code descriptions, including malformed:',1<<W,'distinct prefixes',len(image),'prefix bits',L,'omitted target',missing)
