"""Finite comparisons for edition 13. These exercise local arguments only."""

# results/E/cycle62.md
from itertools import product
A = [(0,1,1),(0,1,1),(2,0,1)]
W = [[(0,0,2),(2,1,1),(0,2,0)],[(1,0,1),(1,1,2),(0,2,1)]]
def mul(edges,x,rev=False):
    y=[0]*3
    for i,j,w in edges:
        if rev: i,j=j,i
        y[j]=(y[j]+x[i]*w)%3
    return y
def plus(x,y): return [(i+j)%3 for i,j in zip(x,y)]
def dot(x,y): return sum(i*j for i,j in zip(x,y))%3
xs=list(product(range(3),repeat=3))
for z in xs:
    t=plus(mul(W[0],z,True),mul(A,mul(W[1],z,True),True))
    for x in xs:
        assert dot(t,x)==dot(z,plus(mul(W[0],x),mul(W[1],mul(A,x))))
print(len(xs))


# results/R/cycle62.md
from itertools import product
def dot(x,y):
    return (x&y).bit_count()%2
count=0
# Two blocks each of dimension two, each offset list misses 11.
for rows in product(range(16),repeat=3):
    kernel=[z for z in range(16) if not any(dot(z,r) for r in rows)]
    a=sum(z<4 for z in kernel)
    if a>2 or len(kernel)>2*a:
        continue
    image={x^y^z for x,y,z in product(*[(0,r) for r in rows])}
    assert len({i^u^(v<<2) for i in image for u in range(3)
                for v in range(3)})==16
    count+=1
print("R62 filtered systems",count)


# results/X/cycle63.md
from itertools import product
cases=0
for lab in product(range(16),repeat=3):
    def G(i,x,y): return (lab[i]>>(2*x+y))&1
    def eval5(x,y,z):
        p=G(0,x,y)
        q=G(1,z,x)
        return p,q,G(2,p,q)
    for x,y,z in product(range(2),repeat=3):
        p,q,v=eval5(x,y,z)
        for i in range(3):
            d=eval5(x^(i==0),y^(i==1),z^(i==2))[2]^v
            if i==0:
                c=G(2,G(0,x^1,y),G(1,z,x^1))^v
            elif i==1:
                c=(G(0,x,y^1)^p)&(G(2,p^1,q)^v)
            else:
                c=(G(1,z^1,x)^q)&(G(2,p,q^1)^v)
            assert c==d
            cases+=1
print(cases)


# results/X/cycle64.md
from itertools import product
count=0
for s in product(range(4),repeat=6):
    for g in product((0,1),repeat=5):
        changes=sum(a!=b for a,b in zip(s,s[1:]))
        drops=sum((x&~y).bit_count() for x,y,z in zip(s,s[1:],g) if not z)
        assert changes<=sum(g)+2*(sum(g)+1)+2*drops
        count+=1
print(count)


# results/A/cycle64.md
from itertools import product
def good(a,b):
    for x,y in zip(a,b):
        if x!=y:
            return x&y==x
    return True
for q in (1,2,3):
    for r in (1,2,3):
        seq=list(product(range(2**q),repeat=r))
        longest={}
        for b in seq:
            longest[b]=1+max((v for a,v in longest.items() if good(a,b)),default=0)
        assert max(longest.values())==(q+1)**r
print("batch runs",9)

# A64b. Check the shrink alternative on all small matrices and row samples
# meeting its coverage promise. Verify the threshold before discarding rows.
total = 0
for rows in product(range(8), repeat=4):
    for u in range(1,16):
        W = [sum(1<<i for i in range(4) if (rows[i]>>j)&1)&u
             for j in range(3)]
        S = [w for w in W if 3*w.bit_count() >= u.bit_count()]
        for a in range(16):
            if a & ~u or any(not (a&w) for w in S):
                continue
            assert all(3*w.bit_count()<u.bit_count() for w in W if not a&w)
            total += 1
print('shrink', total)

# PI-88. Enumerate all adaptive binary answer trees with two probes
# and a final guess over four possible marked addresses.
hits = 0
for tree in product(range(4), repeat=7):
    success = set()
    for mark in range(4):
        i = 0
        for depth in range(2):
            i = 2*i+1+int(mark == tree[i])
        if tree[i] == mark:
            success.add(mark)
    assert success <= {tree[0],tree[1],tree[3]}
    hits += 1
print('first change', hits)
