"""Independent finite cap comparison and concrete fixed-program trace checks.
Not a model-theoretic or Cook-translation mechanization."""
from pathlib import Path
import runpy,random
base=Path(__file__).resolve().parents[2]/'C1689_C1696'/'A1690'/'check.py'
# Replay the existing canonical finite local-evaluation fixture in the audit.
runpy.run_path(str(base))
S=dict(pow_checks=0,early_checks=0,cofinal_length_checks=0,total_record_checks=0)
def cap(L,N,d):
    if d<=0:return False
    if L==0:return True
    if d>=L.bit_length():
        S['early_checks']+=1
        return True
    v=1
    for _ in range(d):v=min(L,v*(N+2))
    return v==L
for L in range(256):
    for N in range(16):
        for d in range(10):
            assert cap(L,N,d)==(d>0 and L<=(N+2)**d)
            S['pow_checks']+=1
rng=random.Random(1918)
for n in (64,128,256,512,1024):
    # An explicit NUMERIC smash bound, not an upper-bound-length unary carrier.
    upper=1<<(n.bit_length()**2)
    if upper.bit_length()>n:continue
    for k in range(1,12):
        if n**k>upper:continue
        length=n**k;assert length.bit_length()<=n
        for Flen in (0,1,n,rng.randrange(n,n*n)):
            assert cap(length,Flen,n);S['cofinal_length_checks']+=1
        # Complete framed cert + local trace record length; bounded by another
        # external power of n, not separately capped fields with no sum bound.
        record=3*length+2*length.bit_length()+32
        if record<=upper:
            assert cap(record,0,n);S['total_record_checks']+=1
print(S)
