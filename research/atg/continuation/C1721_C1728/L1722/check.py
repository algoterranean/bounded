from random import Random
r=Random(1722)
slope=changed=0
for _ in range(4000):
    m=r.randrange(3,40);j=r.randrange(1,12);K=r.randrange(1,10);C=r.randrange(0,10)
    F=r.randrange(0,m+1) if j==1 else r.randrange(m**(j-1)+1,m**j+1)
    p=m-2;bound=(p+F+2)**(2*K+C)
    assert m**(K*j+C)<=bound
    d=r.randrange(1,15)
    assert (p+F+2)**d <= m**(d*(j+1))
    slope+=1
    a,b=r.randrange(1,8),r.randrange(1,8)
    m2=m**b
    assert m<=m2**a and m2<=m**b
    assert m**(K*b*j+C)<=m2**(a*K*b*j+a*C)
    changed+=1
# Keep all numbers finite and small enough to materialize numeric horizons, not giant words.
horiz=0
for N in range(3,10):
    for d in range(1,15):
        assert (2*N+2)**d <= N**(3*d) <= N**((d+2)**2)
        assert (N+2)**d<=N**(2*d)<=N**((d+2)**2)
        horiz+=1
# Numeric cap cannot be a polynomially visible word bound under length powering.
pad=0
for p in range(2,30):
    for k in range(1,9):
        q=p**k
        assert p**(k+1)>q
        pad+=1
print('window slope arithmetic',slope,'base-change arithmetic',changed,'variable-horizon arithmetic',horiz,'numeric-cap padding contradictions',pad)
