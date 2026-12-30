"""Recognize geometric minimum rank n and recover the complete finite-field
splitting-degree profile from the binary pair algebra, without extension witnesses."""
from classify import *
from math import gcd,lcm
def phi(n):return sum(gcd(j,n)==1 for j in range(1,n+1))
def profile(T,n):
    if n<1 or len(T)!=n**3 or any(v not in (0,1)for v in T)or not concise(T,n):return 'guard',None
    E=pair_basis(slices(T,n),n)
    if len(E)!=n:return 'outside',None
    X=[a for a,b in E]
    if any(mm(a,b)!=mm(b,a)for a in X for b in X):return 'outside',None
    SQ=[mm(a,a)for a in X]
    if rank([vectorize(a,n)for a in SQ],n*n)!=n:return 'outside',None
    # E is finite commutative reduced, product of fields. Compute dimensions
    # f(e)=dim Fix(Frob^e)=sum gcd(e,d_i) and invert gcd divisor sums.
    f={};cur=X
    for e in range(1,n+1):
        cur=[mm(a,a)for a in cur]
        f[e]=n-rank([vectorize(add(a,b),n)for a,b in zip(X,cur)],n*n)
    divisible={}
    for e in range(1,n+1):
        z=f[e]-sum(phi(j)*divisible[j]for j in range(1,e)if e%j==0)
        assert z>=0 and z%phi(e)==0
        divisible[e]=z//phi(e)
    counts={}
    for d in range(n,0,-1):
        counts[d]=divisible[d]-sum(counts[j]for j in range(2*d,n+1,d))
        assert counts[d]>=0
    assert sum(d*c for d,c in counts.items())==n
    ds=tuple(d for d in range(1,n+1)for _ in range(counts[d]))
    return 'etale',(ds,reduce(lcm,ds,1))
def polymul(a,b,f,d):
    z=0
    for i in range(d):
        if b>>i&1:z^=a<<i
    for i in range(2*d-2,d-1,-1):
        if z>>i&1:z^=f<<(i-d)
    return z
def fieldtensor(d):
    if d==1:return (1,)
    f={2:0b111,3:0b1011,4:0b10011}[d]
    assert all(polymul(a,b,f,d)!=0 for a,b in product(range(1,2**d),repeat=2))
    return tuple((polymul(1<<i,1<<j,f,d)>>h)&1 for i,j,h in product(range(d),repeat=3))
def canonfields(ds):
    z=()
    for d in ds:
        a=fieldtensor(d);z=PW.block(z,a)if z else a
    return z
def main():
    rng=Random(316708);ct=0
    for ds in [(1,),(2,),(3,),(4,),(1,2),(1,3),(2,3),(2,4),(3,4),(1,2,2,3),(1,1,3,4),(4,4)]:
        n=sum(ds)
        for _ in range(4):
            T=conj_tensor(canonfields(ds),n,*(random_inv(n,rng)for _ in range(3)))
            assert profile(T,n)==('etale',(ds,reduce(lcm,ds,1)));ct+=1
            if max(ds)<=2:assert classify(T,n)[0]=='split'
            else:assert classify(T,n)[0]=='outside'
    print('actual multiplication tensor field-degree profiles after binary invertible mode transforms',ct,'max minimum split degree',12)
    c={};j=0
    for T in product((0,1),repeat=8):
        q=profile(T,2);c[str(q)]=c.get(str(q),0)+1
        assert (q[0]=='etale')==(classify(T,2)[0]=='split')
        j+=1
    print('exhaustive binary 2cube geometric-minimal profiles',c)
if __name__=='__main__':main()
