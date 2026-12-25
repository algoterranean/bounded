"""Actual finite recursive Artin-Schreier fields and primitive-root degree tests.
Checks standard examples, not nonstandard model existence."""
from collections import Counter
# k=0 encodes F2, degree1; k>=1 field pair bits a,b over previous.
z=[1]

def mul(a,b,k):
    if k==0: return a & b
    d=1<<(k-1); mask=(1<<d)-1
    a0,a1=a&mask,a>>d; b0,b1=b&mask,b>>d
    t=mul(a1,b1,k-1)
    c0=mul(a0,b0,k-1)^mul(t,z[k-1],k-1)
    c1=mul(a0,b1,k-1)^mul(a1,b0,k-1)^t
    return c0^(c1<<d)

def trace(a,k):
    ret=0
    for _ in range(1<<k):
        ret^=a
        a=mul(a,a,k)
    return ret

checks=Counter()
for k in range(1,5):
    d=1<<(k-1); x=1<<d
    assert trace(z[k-1],k-1)==1
    for y in range(1<<d):
        assert (mul(y,y,k-1)^y)!=z[k-1]
        checks['base_no_root']+=1
    assert (mul(x,x,k)^x)==z[k-1]
    z.append(mul(z[k-1],x,k))
    assert trace(z[k],k)==1
    assert (mul(x^1,x^1,k)^(x^1))==z[k-1]
    checks['tower_fields']+=1
for N in range(2,13):
    modulus=1<<(N+1)
    residue=3%modulus; degree=1
    while residue!=1:
        residue=(residue*3)%modulus;degree+=1
    assert degree==1<<(N-1)
    checks['primitive_orders']+=1
for d in range(1,301):
    z0=pow(3,d)-1
    v=0
    while z0%2==0: z0//=2;v+=1
    d0=d;s=0
    while d0%2==0:d0//=2;s+=1
    assert v==(1 if s==0 else s+2)
    checks['valuations']+=1
print('PI967/969 finite controls PASS',dict(checks))
