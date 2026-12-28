from random import Random
rng=Random(1678)
def sh(a,b):return 1<<(a.bit_length()*b.bit_length())
def bit(x,i):return (x>>i)&1
def fd(y,x,z):
    if y==0:return 0
    u=y//2;j=u.bit_length();r=fd(u,x,z)
    return r if r or bit(x,j)==bit(z,j) else j+1
def low(y,x):
    if y==0:return 0
    u=y//2
    return low(u,x)+sh(u,1)*bit(x,u.bit_length())
scans=bits=prefixes=clocks=0
for _ in range(2000):
    j=rng.randrange(0,100);y=(rng.getrandbits(j-1)|(1<<(j-1))) if j else 0
    x,z=rng.getrandbits(rng.randrange(0,110)),rng.getrandbits(rng.randrange(0,110))
    r=fd(y,x,z)
    assert r==next((i+1 for i in range(j) if bit(x,i)!=bit(z,i)),0)
    assert 0<=r<=j
    for i in range(j):
        if r==0 or i<r-1:assert bit(x,i)==bit(z,i)
        bits+=1
    for a in (x,z):
        L=low(y,a);assert 0<=L<sh(y,1)
        assert a==L+sh(y,1)*(a>>j)
        assert (a>>j).bit_length()==max(a.bit_length()-j,0)
        prefixes+=1
    if not r:assert low(y,x)==low(y,z)
    scans+=1
for _ in range(1200):
    a,b=rng.getrandbits(rng.randrange(0,50)),rng.getrandbits(rng.randrange(0,50))
    assert ((sh(a,1)*sh(b,1))//2).bit_length()==a.bit_length()+b.bit_length()
    assert (sh(a,b)//2).bit_length()==a.bit_length()*b.bit_length()
    clocks+=2
rows=controls=0
for _ in range(500):
    w=rng.randrange(1,30);n=rng.randrange(1,20)
    x=[rng.getrandbits(w) for j in range(n)];z=x[:]
    if rng.randrange(2):
        i=rng.randrange(n);z[i]^=1<<rng.randrange(w)
    X=sum(a<<(w*i) for i,a in enumerate(x));Z=sum(a<<(w*i) for i,a in enumerate(z))
    y=(1<<(n*w))-1;r=fd(y,X,Z)
    expected=next((i for i in range(n) if x[i]!=z[i]),None)
    assert (None if r==0 else (r-1)//w)==expected
    rows+=n;controls+=1
print('notation scan cases',scans,'bit invariant checks',bits,'prefix decomposition checks',prefixes,'exact length clocks',clocks)
print('packed first-row mismatch controls',controls,'represented rows',rows)
