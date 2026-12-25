from random import Random
from itertools import product
from collections import Counter
rng=Random(906)
def rank(A,p):
    A=[list(row) for row in A]
    if not A:return 0
    m=len(A[0]); i=0
    for j in range(m):
        t=next((t for t in range(i,len(A)) if A[t][j]%p),None)
        if t is None:continue
        A[i],A[t]=A[t],A[i]
        f=pow(A[i][j]%p,-1,p)
        A[i]=[x*f%p for x in A[i]]
        for t in range(i+1,len(A)):
            f=A[t][j]%p
            A[t]=[(a-f*b)%p for a,b in zip(A[t],A[i])]
        i+=1
    return i
def affine_count(eqs,s):
    A=[list(a)+[b] for a,b in eqs]
    rr=rank([a for a,b in eqs],2)
    if rank(A,2)>rr:return 0
    return 1<<(s-rr)
def patterns(s,systems,ids):
    b=len(ids)
    h=[]
    for mask in range(1<<b):
        eqs=[row for t,i in enumerate(ids) if (mask>>t)&1 for row in systems[i]]
        h.append(affine_count(eqs,s))
    for bit in range(b):
        for mask in range(1<<b):
            if not ((mask>>bit)&1):h[mask]-=h[mask|(1<<bit)]
    assert min(h)>=0 and sum(h)==1<<s
    return h
def learn(s,systems,p):
    B=[]
    # constant included explicitly at equation-test time
    for i in range(len(systems)):
        pat=patterns(s,systems,B+[i])
        rows=[[1]+[(x>>j)&1 for j in range(len(B))]+[(x>>len(B))&1] for x,v in enumerate(pat) if v]
        if rank([r[:-1] for r in rows],p)<rank(rows,p): B.append(i)
    return B
def vals(s,systems):
    return [[1]+[int(all(sum(a*b for a,b in zip(row,z))%2==rhs for row,rhs in eqs)) for eqs in systems] for z in product((0,1),repeat=s)]
checks=0; patterns_checked=0
for _ in range(160):
    s=rng.randrange(1,7); systems=[]
    for i in range(rng.randrange(1,11)):
        systems.append([([rng.randrange(2) for j in range(s)],rng.randrange(2)) for u in range(rng.randrange(0,4))])
    A=vals(s,systems)
    for p in (2,3,5):
        B=learn(s,systems,p)
        assert len(B)+1==rank(A,p)
        h=patterns(s,systems,B)
        ct=Counter(sum(row[i+1]<<j for j,i in enumerate(B)) for row in A)
        assert all(h[mask]==ct[mask] for mask in range(len(h)))
        M={}
        for row in A:
            key=tuple(row[i+1] for i in B)
            if key in M:assert M[key]==row
            else:M[key]=row
        checks+=1;patterns_checked+=len(h)
for s in range(1,6):
    sy=[]
    for w in range(1,1<<s):sy.append([([(w>>j)&1 for j in range(s)],1)])
    B=learn(s,sy,2)
    assert len(B)+1==s+1
    A=vals(s,sy)
    assert rank(A,3)==1<<s
print('PASS',checks,'field-rank acquisitions,',patterns_checked,'pattern counts, 5 exponential rank gaps')
def sparse(s,systems,H=()):
    q=len(systems); A={}
    def h(I):
        return affine_count(list(H)+[row for i in I for row in systems[i]],s)
    def resid(I):
        t=h(I)-sum(v for M,v in A.items() if I<=M)
        assert t>=0
        return t
    while resid(frozenset()):
        I=frozenset()
        for i in range(q):
            J=I|{i}
            if resid(J)>0:I=J
        assert I not in A
        A[I]=resid(I)
    return A
def restrict(s,systems,A,H):
    out={}
    for I in sorted(A,key=lambda x:-len(x)):
        v=affine_count(list(H)+[row for i in I for row in systems[i]],s)-sum(c for J,c in out.items() if I<J)
        assert v>=0
        out[I]=v
    return out
checks=0; maskchecks=0
for _ in range(120):
    s=rng.randrange(1,7)
    systems=[[([rng.randrange(2) for j in range(s)],rng.randrange(2)) for i in range(rng.randrange(0,4))]
             for j in range(rng.randrange(1,10))]
    A=sparse(s,systems)
    ev=vals(s,systems)
    target=Counter(frozenset(i for i,x in enumerate(row[1:]) if x) for row in ev)
    assert A==dict(target)
    for bitval in (0,1):
        H=[([1]+[0]*(s-1),bitval)]
        zlist=list(product((0,1),repeat=s))
        ct=Counter(frozenset(i for i,x in enumerate(row[1:]) if x) for row,z in zip(ev,zlist) if z[0]==bitval)
        assert all(restrict(s,systems,A,H)[I]==ct[I] for I in A)
        checks+=1; maskchecks+=len(A)
print('PASS',checks,'pinned triangular support fixtures,',maskchecks,'restricted mask counts')
checks=0
for _ in range(150):
    s=rng.randrange(1,6)
    clauses=[[(rng.randrange(s),rng.randrange(2)) for t in range(rng.randrange(0,5))]
             for j in range(rng.randrange(1,7))]
    patterns_all=[]
    for z in product((0,1),repeat=s):
        patterns_all.append([int(all(z[v]!=b for v,b in cl)) for cl in clauses])
    for mask in range(1,1<<len(clauses)):
        I=[i for i in range(len(clauses)) if mask>>i&1]
        sh=len({tuple(row[i] for i in I) for row in patterns_all})==1<<len(I)
        consistent=all(len({b for i in I for v0,b in clauses[i] if v0==v})<=1 for v in range(s))
        private=all(any(all(v not in [v0 for v0,b in clauses[j]] for j in I if j!=i)
                        for v,b in clauses[i]) for i in I)
        assert sh==(consistent and private)
        checks+=1
print('PASS',checks,'native signed-clause shattering characterizations')
