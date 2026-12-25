from itertools import product
from random import Random
rng=Random(302)
def dot(v,u):return sum(a*b for a,b in zip(v,u))%2
def solve(rows,n):
    rows=[list(x) for x in rows];r=0;pivs=[]
    for j in range(n):
        k=next((i for i in range(r,len(rows)) if rows[i][j]),None)
        if k is None:continue
        rows[r],rows[k]=rows[k],rows[r]
        for i in range(len(rows)):
            if i!=r and rows[i][j]:rows[i]=[a^b for a,b in zip(rows[i],rows[r])]
        pivs.append(j);r+=1
    if any(not any(row[:n]) and row[n] for row in rows):return None
    u=[0]*n
    for i,j in enumerate(pivs):u[j]=rows[i][n]
    return tuple(u)
def image(A,b,u):return tuple(v^dot(row,u) for row,v in zip(A,b))
def randmat(m,p):return [tuple(rng.randrange(2) for j in range(p)) for i in range(m)]
def randv(m):return tuple(rng.randrange(2) for i in range(m))
for _ in range(900):
    m=rng.randrange(1,7);p=rng.randrange(5);q=rng.randrange(5)
    A,b=randmat(m,p),randv(m);B,c=randmat(m,q),randv(m)
    a={image(A,b,u) for u in product((0,1),repeat=p)}
    d={image(B,c,v) for v in product((0,1),repeat=q)}
    null=[h for h in product((0,1),repeat=m) if all(dot(h,col)==0 for col in zip(*A))]
    assert a=={v for v in product((0,1),repeat=m) if all(dot(h,v)==dot(h,b) for h in null)}
    r=solve([A[i]+B[i]+(b[i]^c[i],) for i in range(m)],p+q)
    assert (r is not None)==bool(a&d)
    if r is not None:assert image(A,b,r[:p])==image(B,c,r[p:])
    # A clause fails somewhere exactly iff its false-value system is consistent.
    clause=[(rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(7))]
    bad=solve([A[i]+(b[i]^s^1,) for i,s in clause],p)
    assert (bad is not None)==any(all(z[i]!=s for i,s in clause) for z in a)
for _ in range(500):
    n=4
    cs=[[(rng.randrange(n),rng.randrange(2)) for _ in range(3)] for _ in range(5)]
    for x in product((0,1),repeat=n):
        orig=all(any(x[i]==s for i,s in C) for C in cs)
        compatible=all(any(sum(sel)%2==1 and all(not v or x[i]==s for v,(i,s) in zip(sel,C))
                           for sel in product((0,1),repeat=3)) for C in cs)
        assert orig==compatible
# A subset affine image of {00,01,10} can never have 3 points.
for r in (1,2,3):
    m=2*r;p=3
    for _ in range(500):
        A,b=randmat(m,p),randv(m)
        a={image(A,b,u) for u in product((0,1),repeat=p)}
        if all(all((v[2*j],v[2*j+1])!=(1,1) for j in range(r)) for v in a):
            assert len(a)<=2**r and all(len({(v[2*j],v[2*j+1]) for v in a})<=2 for j in range(r))
print('A302: 900 chart intersections/membership/clauses; 8000 mixed checks; 1500 sampled cover charts')
