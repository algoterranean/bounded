"""Reproduce finite controls in R57, L57, X57, X59 and test the cover dichotomy."""
# R57
from itertools import product
for d in range(2,5):
    n=0
    for coeff in product((0,1),repeat=(1<<d)-1):
        def f(y):
            return sum(coeff[s]*int(y&s==s) for s in range((1<<d)-1))%2
        assert sum(f(y) for y in range(1<<d))%2==0
        n+=1
    print(d,n)

# L57
from itertools import product
count=0
for r in range(1,4):
    for x in product(range(2),repeat=r*r):
        rows=[list(range(i*r,(i+1)*r)) for i in range(r)]
        out=next((row for row in rows if all(x[j]==0 for j in row)),None)
        if out is None:
            out=[next(j for j in row if x[j]) for row in rows]
        assert len(out)==r and out==sorted(set(out)) and len({x[j] for j in out})==1
        count+=1
print(count)

# X57
cases=0
for B in range(4,42,2):
    m=2*B
    def score(a):
        return 2*max(0,a-m+B)-B*(a>m-B)
    for a in range(m+1):
        for c in (range(m+1) if a==m else [a,a+1]):
            delta=score(c)-score(a)+(B//2)*((a>m-B)!=(c>m-B))
            assert delta<=2
            cases+=1
print(cases)

# X59
from itertools import product
n=3
count=0
for A in product((0,1),repeat=n*n):
    left=[sum(A[n*i+j] for i in range(n)) for j in range(n)]
    right=[n-sum(A[n*i:n*i+n]) for i in range(n)]
    assert 2*sum(x*y for x in left for y in right)<=n**4
    count+=1
print(count)

# Four rows, four witnessed columns. Make both possible returned lists concrete.
from itertools import combinations
branches=[0,0]
for rows in product(range(16),repeat=4):
    remaining=15
    cover=[]
    while remaining:
        i=next((i for i,x in enumerate(rows)
                if 2*(x & remaining).bit_count()>=remaining.bit_count()),None)
        if i is None:
            break
        cover.append(i)
        remaining &= ~rows[i]
    if not remaining:
        assert len(cover)<=3
        assert all(any(rows[i]>>j & 1 for i in cover) for j in range(4))
        branches[0]+=1
    else:
        cols=[j for j in range(4) if remaining>>j & 1]
        hit=next(J for r in range(1,4) for J in combinations(cols,r)
                 if all(any((x>>j & 1)==0 for j in J) for x in rows))
        assert len(hit)<=3
        branches[1]+=1
print("cover",*branches)

# Lipschitz and invariance of the capped-orbit score under code shifts.
words=list(product(range(3),repeat=6))
def shift(v,x,y):
    return tuple((a+b)%3 for a,b in zip(v,(x,x,y,y,x+y,x+y)))
def weight(v):
    return sum(bool(a) for a in v)
count=0
for v in words:
    coset={shift(v,i,j) for i,j in product(range(3),repeat=2)}
    best=min(map(weight,coset))
    assert len(coset)==9
    for j in range(6):
        u=v[:j]+((v[j]+1)%3,)+v[j+1:]
        low=min(weight(shift(u,x,y)) for x,y in product(range(3),repeat=2))
        assert abs(weight(v)-best-weight(u)+low)<=2
        count+=1
print("cosets",count)
