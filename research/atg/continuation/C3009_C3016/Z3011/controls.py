from math import gcd,isqrt,prod
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def power(n):
    for e in range(2,n.bit_length()+1):
        lo,hi=2,n
        while lo<=hi:
            m=(lo+hi)//2
            p=m**e
            if p==n:return m,e
            if p<n:lo=m+1
            else:hi=m-1
    return None
def roots(n):
    return [x for x in range(2,n-1) if x*x%n==1]
counts=[0,0,0,0,0]
def factor(n):
    if n==1:return []
    if prime(n):return [n]
    if n%2==0:return [2]+factor(n//2)
    z=power(n)
    if z is not None:return factor(z[0])*z[1]
    counts[4]+=1
    # Brute force is ONLY the toy root oracle; not an algorithmic
    # claim of a feasible factoring procedure.
    x=roots(n)[0]
    d=gcd(x-1,n)
    assert 1<d<n and n%d==0
    return factor(d)+factor(n//d)
for n in range(3,401,2):
    for x in roots(n):
        d=gcd(x-1,n)
        assert 1<d<n and n%d==0
        vals=[1,n-1,x,n-x]
        assert len(set(vals))==4 and all(a*a%n==1 for a in vals)
        counts[0]+=1
    if not prime(n) and power(n) is None:
        assert roots(n)
        counts[1]+=1
        # For each of all four-color assignments on K3, color map
        # preserves edges and yields a genuine mixed root.
        x=roots(n)[0]; vals=[1,n-1,x,n-x]
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    if len({a,b,c})==3:
                        rr=[vals[a],vals[b],vals[c]]
                        z=next(i for i in rr if i not in (1,n-1))
                        assert 1<gcd(z-1,n)<n
                        counts[2]+=1
for n in range(1,401):
    fs=factor(n)
    assert all(prime(t) for t in fs) and prod(fs)==n
    counts[3]+=1
print("nontrivial roots / eligible odd composites / K3 color lifts / complete toy factors / recursive root queries:",*counts)
