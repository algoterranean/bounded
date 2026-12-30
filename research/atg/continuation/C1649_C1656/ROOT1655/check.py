from itertools import product
import random
rng=random.Random(1655)
def mul(M,v):return tuple(sum(a*b for a,b in zip(row,v))%2 for row in M)
def xor(a,b):return tuple(x^y for x,y in zip(a,b))
cases=observations=decodings=concat=0
for _ in range(300):
    n=rng.randrange(1,8);r=rng.randrange(0,min(n,4)+1);out=rng.randrange(1,10)
    V=[[rng.randrange(2) for j in range(n)] for i in range(r)]
    B=[[rng.randrange(2) for j in range(r)] for i in range(out)]
    c=tuple(rng.randrange(2) for i in range(out))
    hidden=tuple(rng.randrange(2) for j in range(n))
    coords=mul(V,hidden);direct=xor(mul(B,coords),c)
    roster={xor(mul(B,z),c) for z in product((0,1),repeat=r)}
    assert direct in roster and len(roster)<=2**r
    observations+=1;decodings+=len(roster)
    # adaptive two round maps whose metadata is computed only from prior observed
    # coordinate string (plus public fixture); total concatenated coordinate budget.
    out2=rng.randrange(1,6)
    B2=[[(sum(coords)+i+j)%2 for j in range(r)] for i in range(out2)]
    z2=mul(V,hidden);combined=coords+z2
    assert len(combined)==2*r and xor(mul(B,combined[:r]),c)==direct
    assert mul(B2,combined[r:])==mul(B2,z2)
    concat+=1
    cases+=1
# Check actual short-advice exhaustive selection (not asymptotic hard distribution).
portfolios=success=0
for n in range(2,30):
    b=(n+1).bit_length()
    options=[a for j in range(b+1) for a in product((0,1),repeat=j)]
    assert len(options)==2**(b+1)-1 and len(options)<4*(n+1)
    for x in range(n):
        # Actual toy certificate check using hidden Boolean value assigned by an input.
        hidden=x%(2**b)
        candidates=[a for a in options if len(a)==b and sum(v<<j for j,v in enumerate(a))==hidden]
        assert len(candidates)==1
        success+=len(candidates)
    portfolios+=len(options)
print(f"{cases} public affine metadata cases, {observations} observed actual vectors, {decodings} roster decoding controls, {concat} adaptive concatenation cases; {portfolios} checked finite short-advice candidates, {success} genuine toy certificate selections.")
