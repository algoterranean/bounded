"""Exact finite-field affine tensor aggregate controls; no native-history factorization claim."""
from itertools import product
from random import Random

def matmul(a,b,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*b)] for row in a]
def mv(a,v,p):
    return [sum(x*y for x,y in zip(row,v))%p for row in a]
def power(a,n,p):
    r=[[int(i==j) for j in range(len(a))] for i in range(len(a))]
    while n:
        if n&1:r=matmul(r,a,p)
        n//=2
        if n:a=matmul(a,a,p)
    return r
def lift(v,d,p):
    ret=[1]
    for j in range(1,d+1):
        for ix in product(range(len(v)),repeat=j):
            c=1
            for i in ix:c=c*v[i]%p
            ret.append(c)
    return ret
def lifted_mat(a,d,p):
    r=len(a);words=[()]+[ix for j in range(1,d+1) for ix in product(range(r),repeat=j)]
    m=[]
    for ix in words:
        row=[]
        for iy in words:
            v=0
            if len(ix)==len(iy):
                v=1
                for i,j in zip(ix,iy):v=v*a[i][j]%p
            row.append(v)
        m.append(row)
    return m
def aggregate(a,v,d,t,p):
    m=lifted_mat(a,d,p);n=len(m);w=lift(v,d,p)
    trans=[row+[0]*n for row in m]+[[int(i==j) for j in range(n)]*2 for i in range(n)]
    return mv(power(trans,t,p),w+[0]*n,p)[n:]
def tensor_words(r,D):
    return [()]+[ix for j in range(1,D+1) for ix in product(range(r),repeat=j)]
def feature(v,word,p):
    o=1
    for i in word:o=o*v[i]%p
    return o
def ordered_lift(A,z,polys,T,p):
    # polys[j] : dictionary ordered monomial -> coefficient
    l=len(polys);r=len(z)
    deg=[max((len(w) for w in P),default=0)for P in polys]
    D=[sum(deg[j:])for j in range(l+1)]
    keys=[(j,w)for j in range(l+1)for w in tensor_words(r,D[j])]
    at={key:i for i,key in enumerate(keys)}
    rows=[[0]*len(keys)for _ in keys]
    for ix,(j,w)in enumerate(keys):
        for v in product(range(r),repeat=len(w)):
            c=1
            for x,y in zip(w,v):c=c*A[x][y]%p
            rows[ix][at[j,v]]=(rows[ix][at[j,v]]+c)%p
            if j:
                for u,coef in polys[j-1].items():
                    rows[ix][at[j-1,u+v]]=(rows[ix][at[j-1,u+v]]+c*coef)%p
    init=[feature(z,w,p)if j==0 else 0 for j,w in keys]
    return mv(power(rows,T,p),init,p)[at[l,()]]
def ordered_direct(A,z,polys,T,p):
    s=[1]+[0]*len(polys)
    for _ in range(T):
        val=[sum(c*feature(z,w,p)for w,c in P.items())%p for P in polys]
        for j in range(len(polys),0,-1):s[j]=(s[j]+s[j-1]*val[j-1])%p
        z=mv(A,z,p)
    return s[-1]
def main():
    rng=Random(872);cases=0;coords=0
    for p in (2,3,5):
        for d in range(4):
            for _ in range(20):
                r=rng.choice((1,2));a=[[rng.randrange(p) for _ in range(r)]for _ in range(r)]
                v=[rng.randrange(p) for _ in range(r)];t=rng.randrange(1,30)
                actual=[0]*len(lift(v,d,p));z=v[:]
                for i in range(t):
                    actual=[(x+y)%p for x,y in zip(actual,lift(z,d,p))]
                    z=mv(a,z,p)
                out=aggregate(a,v,d,t,p);assert out==actual;cases+=1;coords+=len(out)
    # Swap map period two, huge t; sum of two-lifts per full period plus tail.
    p=5;d=3;a=[[0,1],[1,0]];v=[1,2];t=10**12+1
    one=lift(v,d,p);two=lift([2,1],d,p)
    want=[((t//2)*(x+y)+(t%2)*x)%p for x,y in zip(one,two)]
    assert aggregate(a,v,d,t,p)==want
    order_controls=0
    for p in (2,3,5):
        for _ in range(20):
            r=2;A=[[rng.randrange(p)for _ in range(r)]for _ in range(r)]
            z=[rng.randrange(p)for _ in range(r)]
            l=rng.choice((1,2,3));polys=[]
            for j in range(l):
                polys.append({():rng.randrange(p),(0,):rng.randrange(p),(1,):rng.randrange(p)})
            T=rng.randrange(0,10)
            assert ordered_lift(A,z,polys,T,p)==ordered_direct(A,z,polys,T,p)
            order_controls+=1
    print(f'G872: {cases} finite matrix/aggregate cases; {coords} exact lifted coordinates; one 10^12+1 step periodic power; {order_controls} exact ordered-correlation controls PASS')
if __name__=='__main__':main()
