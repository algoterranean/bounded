"""Finite checks of dyadic anchors, binary products and local recovery."""
from itertools import product, combinations

def product2(x,y):
    a,b,c,d=x
    e,f,g,h=y
    A=(a^d)&(e^h)
    B=(c^d)&e
    C=a&(f^h)
    D=d&(g^e)
    E=(a^b)&h
    F=(c^a)&(e^f)
    G=(b^d)&(g^h)
    return A^D^E^G, C^E, B^D, A^B^C^F

for data in product(range(2),repeat=8):
    x,y=data[:4],data[4:]
    assert product2(x,y)==tuple((x[i*2]&y[j])^(x[i*2+1]&y[j+2])
                                 for i in range(2) for j in range(2))

def scatter(pair):
    seen=set()
    rows,cols=[],[]
    for key in pair:
        send=key>=0 and key not in seen
        seen.add(key)
        rows.extend([int(send and key//2==i) for i in (0,1)])
        cols.extend([int(send and key%2==i) for i in (0,1)])
    return product2([rows[i] for i in (0,2,1,3)],cols)

for a in product(range(-1,4),repeat=4):
    v,w=scatter(a[:2]),scatter(a[2:])
    assert tuple(x|y for x,y in zip(v,w))==tuple(int(k in a) for k in range(4))
# Without local deduplication, equal addresses cancel.
assert product2((1,1,0,0),(1,0,1,0))==(0,0,0,0)
print("products 256 scatter 625")
for x in range(1 << 12):
    runs = set()
    for k in (1,2,4,8):
        for a in range(k,13,k):
            if not (x >> (a-1)) & 1:
                continue
            l = next((i for i in range(2*k) if i>=a or not ((x>>(a-1-i))&1)),2*k)
            r = next((i for i in range(2*k) if not ((x>>(a+i))&1)),2*k)
            if k <= l+r < 2*k:
                runs.add(l+r)
    assert runs == {len(s) for s in bin(x)[2:].split('0') if s}
print('4096 words checked')

from itertools import combinations,product
dot=lambda a,b: (a&b).bit_count()%2
count=0
for u,v in combinations(range(1,64),2):
    for rhs in product(range(2),repeat=2):
        for slope in range(8):
            def covered(y):
                return {dot(x,y^slope) for x in range(8)
                     if (dot(u,x+8*y),dot(v,x+8*y))==rhs}=={0,1}
            assert any(covered(y) for y in range(8))
            count+=1
print("R41 exact distance",count)
