"""Exact finite algebra/encoding controls, not security experiments."""
from itertools import permutations, product
from random import Random
from math import isqrt
rng=Random(1176)
checks=0

def dot(row, x): return (row & x).bit_count() & 1

def hashmat(rows, x): return sum(dot(row,x)<<j for j,row in enumerate(rows))

def cipher(rows,a,z): return z ^ hashmat(rows,a)

# Exhaust every small permutation and genuine preimage.
for p in permutations(range(4)):
    for a in range(4):
        for rows in product(range(4), repeat=2):
            for z in range(4):
                c=cipher(rows,a,z)
                for w in range(4):
                    if p[w]==p[a]:
                        assert c ^ hashmat(rows,w)==z
                        checks+=1
# Explicit collision regression. A generic OWF need not be injective,
# so unmodified preimage witnesses are not necessarily sufficient.
p=[0,0,1,1]; a=0; w=1; rows=[1]; z=0
assert p[a]==p[w] and (cipher(rows,a,z)^hashmat(rows,w))!=z
checks+=1

# Actual slots (different widths) and guarded selectors.
for trial in range(200):
    q=rng.randint(1,6)
    K=rng.randint(1,12)
    z=rng.randrange(1<<q)
    slots=[]
    for i in range(K):
        l=rng.randint(1,8)
        perm=list(range(1<<l)); rng.shuffle(perm)
        a=rng.randrange(1<<l)
        rows=[rng.randrange(1<<l) for j in range(q)]
        c=cipher(rows,a,z)
        slots.append((perm,perm[a],rows,c,a))
    for i,(perm,y,rows,c,a) in enumerate(slots):
        for w in range(len(perm)):
            if perm[w]==y:
                assert c^hashmat(rows,w)==z
                checks+=1
    guard=[rng.choice([True,False]) for i in range(K)]
    # Selecting any valid witness in any enabled branch works.
    for i,en in enumerate(guard):
        if en:
            perm,y,rows,c,a=slots[i]
            assert c^hashmat(rows,perm.index(y))==z
            checks+=1

# XOR with independent random pad is exactly uniform (ideal hybrid).
for q in range(1,9):
    for z in range(1<<q):
        assert len({z^r for r in range(1<<q)})==1<<q
        checks+=1

# Scale inequalities for the ordinary-security block alternative.
for n in range(256,8193):
    q=max(1,isqrt(isqrt(n))); K=isqrt(n)
    for i in [1,max(1,K//2),K]:
        l=n//(i*q)
        assert q*l<=n//i and l>=1
        checks+=2
print(f'{checks} finite controls passed')
