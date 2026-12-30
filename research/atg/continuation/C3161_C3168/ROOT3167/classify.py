"""No supplied extension factors: detect minimally ranked GF4 forms of
the binary unit tensor and compute exact F2 rank on that stratum."""
from centroid import *

def vectorize(M,n):return xor(a<<(n*i)for i,a in enumerate(M))
def classify(T,n):
    if n<1 or len(T)!=n**3 or any(v not in (0,1)for v in T)or not concise(T,n):return 'guard',None
    E=pair_basis(slices(T,n),n)
    if len(E)!=n:return 'outside',None
    X=[a for a,b in E]
    if any(mm(a,b)!=mm(b,a)for a in X for b in X):return 'outside',None
    squares=[mm(a,a)for a in X]
    if any(mm(b,b)!=a for a,b in zip(X,squares)):return 'outside',None
    # Frobenius-id has rank t on F2^s×F4^t, because each quadratic
    # factor has a one-dimensional fixed F2 line and one-dimensional image.
    t=rank([vectorize(add(a,b),n)for a,b in zip(X,squares)],n*n)
    assert 2*t<=n
    return 'split',(n-2*t,t,n+t)

def canon(s,t):
    n=s+2*t
    z=PW.diag(s) if s else ()
    for _ in range(t):z=PW.block(z,PW.M)if z else PW.M
    assert len(z)==n**3
    return z

def main():
    # Exact brute finite GF4 controls for tiny square case. Use packed
    # 2-bit coordinates in word so XOR is addition of all coordinates.
    f4vectors=tuple(product(range(4),repeat=2))
    R={sum(PW.mul4(PW.mul4(a[i],b[j]),c[h])<<(2*((i*2+j)*2+h)) for i,j,h in product(range(2),repeat=3))
       for a,b,c in product(f4vectors,repeat=3)}
    W={a^b for a,b in product(R,repeat=2)}
    n2={'guard':0,'outside':0,'split':0};types={}
    for T in product((0,1),repeat=8):
        out,c=classify(T,2);n2[out]+=1
        if out=='guard':continue
        assert (out=='split')==(sum(v<<(2*i)for i,v in enumerate(T))in W)
        if c:
            types[c]=types.get(c,0)+1
            assert (decision(T,2)[0]=='yes')==(c[1]==0)
    print('GF4 exact rank≤2 oracle size',len(R),len(W),'binary shapes',n2,'classified types',sorted(types.items()))
    rng=Random(316706);ct=0;neg=0
    for n in range(1,10):
        for t in range(n//2+1):
            s=n-2*t;T=canon(s,t)
            for _ in range(3):
                T1=conj_tensor(T,n,*(random_inv(n,rng)for _ in range(3)))
                assert classify(T1,n)==('split',(s,t,n+t))
                assert (decision(T1,n)[0]=='yes')==(t==0);ct+=1;neg+=bool(t)
    print('mode-transformed exact rank-type controls',ct,'nonbinary types',neg)
if __name__=='__main__':main()
