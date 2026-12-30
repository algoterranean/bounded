"""Hidden hard-table bank finite controls; no all-circuit search claim."""
from random import Random
from decimal import Decimal,getcontext
getcontext().prec=70
D=Decimal
rng=Random(2962)
# finite small arity exact check
for r in range(5,16):
    assert 2**r<(r-1)**4
print('11 exact finite parity arity bounds')
# analytic tail bound constants numerically checked over broad range;
# asymptotic inequality is supplied in NOTE, not inferred from this loop.
for r in range(16,129):
    a=D(2)**(D(r)/4)
    lnC=(2*a+2)*(3*a).ln()+a*D(16).ln()
    assert lnC<=a*a
    assert 2**(r//2)>=r+2
print('113 analytic calibration controls; geometric tail <= 2^-17')
def vars_bits(n):
    N=1<<n
    return [sum(1<<x for x in range(N) if x>>j&1) for j in range(n)]
# Actual every two-NAND DAG over 5 bits, output last gate; parity half.
n=5;N=1<<n;mask=(1<<N)-1;vs=vars_bits(n);p=sum(1<<x for x in range(N) if x.bit_count()&1);cases=0
for a in range(n):
  for b in range(n):
    u=vs+[mask^(vs[a]&vs[b])]
    for c in range(n+1):
      for d in range(n+1):
        out=mask^(u[c]&u[d])
        assert (out^p).bit_count()==N//2
        cases+=1
print('actual bounded fan-in two-NAND vs parity',cases,'exhaustive circuit skeletons')
# Hidden fixed random bank (no secret key exposed), deterministic prefix oracle.
Hsize=1<<17;bank=rng.getrandbits(Hsize)
def alpha(x):
    r=len(x).bit_length();N=1<<r
    if r<16:return sum(1<<i for i in range(N) if i.bit_count()&1),N
    if N>Hsize:return 0,0 # oversized default, guarded out on chosen paths
    return bank&((1<<N)-1),N
a,na=alpha((0,)*(2**15));b,nb=alpha((1,)*(2**16-1))
assert a==b and na==nb==2**16
c,nc=alpha((0,)*(2**16))
assert nc==2**17 and c&((1<<na)-1)==a
assert alpha((0,)*(2**17))==(0,0)
# Evaluate a finite sample of actual size<=16 NAND circuits on all 2^16 inputs.
n=16;N=1<<n;mask=(1<<N)-1
# fast periodic truth table construction
vs=[]
for j in range(n):
    low=(1<<(1<<j))-1
    pattern=low<<(1<<j)
    width=1<<(j+1)
    while width<N:
        pattern|=pattern<<width;width*=2
    vs.append(pattern)
for _ in range(128):
    z=vs[:]
    for i in range(16):
        p,q=rng.randrange(len(z)),rng.randrange(len(z));z.append(mask^(z[p]&z[q]))
    agree=N-(z[-1]^a).bit_count()
    assert agree*16<=N*9
print('actual fixed-bank prefix/consistency 4 controls; 128 sampled size16 circuits full table agreement<=9/16 (not exhaustive hard test)')
