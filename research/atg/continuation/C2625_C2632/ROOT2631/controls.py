"""Controls against D2626's literal two-parent packed NAND recurrence."""
import random
def pack(n,rows):
    w=(n+len(rows)).bit_length()
    return sum((a+(b<<w))<<(2*w*j) for j,(a,b) in enumerate(rows))
def packed(n,g,c,x):
    s=x%(1<<n); w=(n+g).bit_length()
    for j in range(g):
        a=(c>>(2*j*w))%2**w;b=(c>>((2*j+1)*w))%2**w
        z=1-(((s>>a)&1)*((s>>b)&1))
        s=(s+(z<<(n+j)))%(1<<(n+g))
    return (s>>(n+g-1))&1
def direct(n,rows,x):
    a=[(x>>i)&1 for i in range(n)]
    for u,v in rows:
        x=a[u] if u<len(a) else 0; y=a[v] if v<len(a) else 0
        a.append(1-x*y)
    return a[-1]
def prefix(n,rows,l):
    c=pack(n,rows); g=len(rows)
    return tuple(packed(n,g,c,x) for x in range(1<<l))
def restrict(n,rows,l):
    assert 1<=l<=n and rows
    # A valid zero wire using three NANDs.
    r=[(0,0),(0,l),(l+1,l+1)]; zero=l+2
    for j,(a,b) in enumerate(rows):
        def tr(u):
            if u<l:return u
            if u<n:return zero
            if u<n+j:return l+3+(u-n)
            return zero
        r.append((tr(a),tr(b)))
    return r
def lift(l,rows,n,g):
    assert rows and g-len(rows)>=2
    r=[tuple(u if u<l else n+(u-l) for u in pair) for pair in rows]
    d=g-len(r); b=d%2; a=(d-3*b)//2
    for k in [3]*b+[2]*a:
        o=n+len(r)-1
        t=n+len(r)
        r.append((o,o))
        if k==2:r.append((t,t))
        else:r.extend([(o,t),(t,t+1)])
    assert len(r)==g
    return r
def valid(n,g,rng):
    return [(rng.randrange(n+j),rng.randrange(n+j)) for j in range(g)]
def main():
    rng=random.Random(2631); restriction=embedding=physical=0
    for n in range(2,10):
        for l in range(1,n+1):
            for g in [1,2,5]:
                w=(n+g).bit_length()
                rows=[(rng.randrange(2**w),rng.randrange(2**w)) for _ in range(g)]
                r=restrict(n,rows,l)
                old=prefix(n,rows,l); new=prefix(l,r,l)
                assert old==new and len(r)==g+3
                restriction+=len(old)
                assert old==tuple(direct(n,rows,x) for x in range(1<<l))
                physical+=len(old)
                smaller=valid(l,g,rng)
                for pad in (2,3,4,5,7):
                    lifted=lift(l,smaller,n,g+pad)
                    assert prefix(l,smaller,l)==prefix(n,lifted,l)
                    embedding+=1<<l
    # Nontrivial prefix longer than actual fixed source-code width.
    n=32;k=1;g=n**k;l=(k+1)*5
    assert n**(k+1)==1<<l and 2*g*(n+g).bit_length()<1<<l
    r=valid(l,g-2,rng)
    assert prefix(l,r,l)==prefix(n,lift(l,r,n,g),l)
    print("physical recurrence matches",physical)
    print("arbitrary/malformed code high-zero restrictions",restriction)
    print("2/3 NAND exact padding and wire-renaming",embedding)
    print("actual parameter n=32, k=1, output 1024, fixed code bits",2*g*(n+g).bit_length(),":",1<<l,"verified rows")
if __name__=="__main__":main()
