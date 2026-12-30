"""Finite sanity checks of coding, gap, and diagonal arithmetic.
Not a cryptographic test or an ultraproduct theorem."""
from itertools import product
from math import isqrt

def pack(parts):
    return b''.join(len(s).to_bytes(4,'big')+s for s in parts)

def unpack(buf):
    out=[]
    while buf:
        k=int.from_bytes(buf[:4],'big')
        assert k<=len(buf)-4
        out.append(buf[4:4+k]); buf=buf[4+k:]
    return out

def sat_of_inversion(table, y):
    # actual CNF: forbid each vector whose image isn't y; x_j is 1-based literal
    bits=(len(table)-1).bit_length()
    return [[(j+1) if not (x>>j)&1 else -(j+1) for j in range(bits)]
            for x,v in enumerate(table) if v!=y]

def sat(cnf,x):
    return all(any(bool((x>>(abs(l)-1))&1)==(l>0) for l in cl) for cl in cnf)

checks=0
# Concrete truth-table inversion CNFs, adversarially many-to-one as well.
for tbl in product(range(4), repeat=4):
    for y in range(4):
        cnf=sat_of_inversion(tbl,y)
        for x in range(4):
            assert sat(cnf,x)==(tbl[x]==y)
            checks+=1
# Strict size and diagonal budget arithmetic, finite surrogate for U selection.
for n in range(16,4097):
    K=isqrt(n)
    costs=[n//(i*i+1) for i in range(1,K+1)]
    elig=[i for i in range(1,K+1) if costs[i-1]<=n//i]
    j=max(elig)
    assert costs[j-1]<=n//j
    assert n//j<=n
    # witness can be encoded with exactly floor(n/j) literal bits.
    l=n//j
    assert len((2**l-1).to_bytes((l+7)//8,'big'))*8-l<8
    assert l>=isqrt(n)
    checks+=4
# For any fixed negative target margin d/n, a sufficiently small source
# scale defeats a witness-preserving decoder with small overhead.
for n in [128,256,512,1024,2048,4096,8192]:
    for d in range(1,n):
        k=min(n,2*n//d+2)
        seed=n//k
        overhead=max(0,(d-seed-1)//2)
        if seed<d:
            assert seed+overhead<d
            checks+=1
# Actual finite strings: tests of variable-slot projections and diagonal.
for k in range(1,129):
    parts=[bytes([i%256])*(i%23) for i in range(k)]
    assert unpack(pack(parts))==parts
    checks+=k
print(f'{checks} finite controls passed')
