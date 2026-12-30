"""Finite exact small-gap/cardinality and source-list-mask controls.
The toy mask computes an explicit tiny range, NOT the cryptographic optimizer.
"""
from fractions import Fraction
from random import Random
rng=Random(2954);cases=0;good=0;selected=0
for a in (2,3,7,16,31,127,256,1024,4096):
    L=a.bit_length();g=max(1,a//L);b=a+g;t=8*L
    assert 2*L*g>=a
    M=2**((b-1).bit_length());assert b<=M<=2*b
    # Freeze hidden bank; deterministic function may depend on it arbitrarily.
    # Use explicit finite injective shift for worst-case missing cardinality.
    R=[rng.getrandbits(20) for _ in range(16)];shift=sum(R)%b
    f=lambda x:(x+shift)%b
    image={f(x) for x in range(a)}
    G=b-len(image);assert G>=g and t*G>=M
    assert Fraction((M-G)**t,M**t)<=Fraction(1,2)
    for _ in range(50):
        ys=[rng.randrange(M) for _ in range(t)] # unconditioned draw
        # Semantic success used only in audit, not to resample.
        event=any(y<b and y not in image for y in ys)
        # Tiny model mask computed from explicit finite range, actual y list.
        marks=[y<b and y in image for y in ys]
        first=next((i for i,y in enumerate(ys) if y<b and not marks[i]),None)
        assert (first is not None)==event
        if event:
            good+=1;assert ys[first] not in image and 0<=ys[first]<b;selected+=1
        cases+=1
    print('small-gap a,b,t',a,b,t,'exact fail<=1/2, raw bit draw space',M)
print('unconditioned toy packets',cases,'ambient good',good,'visible scan sound',selected)
# Arithmetic uniform exponent shift finite control, for a common equal-size
# old/fresh sample space. Not a replacement for measure conditioning proof.
n=11
for c in range(1,8):
    A=n**c; e=1; M=32; G=16
    assert A<=e*n**c and e*M<=2*G and A*M<=G*n**(c+1)
print('7 fixed-exponent amplification controls')
for L in (16,32,64,128):
    D=1000;actual=Fraction(1,2**L)
    assert actual<=Fraction(1,D) 
print('4 rare-single-counterexample zero-answer controls')
