"""Finite regression for C1107; not a proof of Frege lower bounds."""
from itertools import product, combinations
from math import prod, comb
from random import Random
rng=Random(1107)

def rank_mod(cols,p):
    if not cols: return 0
    A=[list(c) for c in cols]
    r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]%p),None)
        if k is None: continue
        A[k],A[r]=A[r],A[k]
        inv=pow(A[r][j]%p,-1,p)
        A[r]=[(v*inv)%p for v in A[r]]
        for k in range(r+1,len(A)):
            f=A[k][j]
            if f: A[k]=[(x-f*y)%p for x,y in zip(A[k],A[r])]
        r+=1
        if r==len(A): break
    return r

def lag(nodes,i,t,p):
    return prod((t-v)*pow((nodes[i]-v)%p,-1,p) for j,v in enumerate(nodes) if j!=i)%p

def dense_factors(m,r,p):
    K=(r-1)*(m-1)+1
    aa=list(range(m));bb=list(range(m,m+K));assert m+K<=p
    first=[[lag(bb,k,a,p) for a in aa] for k in range(K)]
    tail=[[lag(aa,i,b,p) for i in range(m)] for b in bb]
    return [first]+[tail]*(r-1)

def validate(U,m,p):
    K=len(U[0]);r=len(U); ncoords=0
    for I in product(range(m),repeat=r):
        got=sum(prod(U[h][k][I[h]] for h in range(r)) for k in range(K))%p
        assert got==int(len(set(I))==1);ncoords+=1
    z=[min(sum(U[h][k][i]==0 for k in range(K)) for i in range(m)) for h in range(r)]
    deficit=(r-1)*(m-1)+1-K
    for S in combinations(range(r),r-2): assert sum(z[h] for h in S)>=deficit
    return ncoords

def parity(x):return x.bit_count()&1
def star_direct(a,bs):return prod(parity(a&b) for b in bs)
def star_lift(a,bs,b,d):
    supports=[S for S in range(1,1<<b) if S.bit_count()<=d]
    total=0
    for T in supports:
        coeff=sum((S&a)==S for S in supports if S&T==T)%2
        total^=coeff*star_direct(T,bs)
    return total

def main():
    dense=sparse=star=flat=0
    for m,r,p in product((2,3,4),(2,3,4,5),(23,31)):
        U=dense_factors(m,r,p)
        assert all(x for factor in U for col in factor for x in col)
        dense+=validate(U,m,p)
        for s in range(1,r):
            cols=[[prod(U[h][k][i] for h,i in zip(range(r-s,r),I))%p
                   for I in product(range(m),repeat=s)] for k in range(len(U[0]))]
            assert rank_mod(cols,p)==s*(m-1)+1
        V=[[[int(i==k) for i in range(m)] for k in range(m)] for _ in range(r)]
        sparse+=validate(V,m,p)
        # Append cancelling pairs, including zero coordinates, preserve tensor.
        W=[[col[:] for col in f] for f in V]
        for h in range(r):
            c=[rng.randrange(p) for _ in range(m)]
            W[h].extend([c,[(p-x)%p for x in c] if h==0 else c[:]])
        sparse+=validate(W,m,p)
    vertices=[(a,b) for a in range(1,8) for b in range(1,8) if parity(a&b)]
    adj=lambda u,v:not(parity(u[0]&v[1]) or parity(v[0]&u[1]))
    triangles=[T for T in combinations(range(len(vertices)),3)
               if all(adj(vertices[i],vertices[j]) for i,j in combinations(T,2))]
    incidences=[sum(i in T for T in triangles) for i in range(len(vertices))]
    assert len(vertices)==28 and len(triangles)==28 and set(incidences)=={3}
    assert len(vertices)%3!=0
    # General condition d prime not dividing p(p−1) via direct arithmetic.
    for p,d in ((2,3),(3,5),(5,3),(7,5),(11,3),(13,5)):
        assert p%d and (p-1)%d and ((p**d-1)*p**(d-1))%d
    for b,d in product(range(1,4),range(1,5)):
        cols=[]
        for a in range(1<<b):
            col=[]
            for bs in product(range(1<<b),repeat=d):
                v=star_direct(a,bs)
                assert v==star_lift(a,bs,b,d)
                star+=1;col.append(v)
            cols.append(col)
        H=sum(comb(b,j) for j in range(1,min(b,d)+1))
        assert rank_mod(cols,2)==H;flat+=1
    print(f"PASS: {dense} dense tensor coordinates; {sparse} sparse tensor coordinates; "
          f"28-vertex graph, 28 frames, uniform incidence 3; {star} Boolean star coordinates; {flat} exact flattening ranks.")
if __name__=='__main__':main()
