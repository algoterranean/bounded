from itertools import product
from fractions import Fraction
# Count recovery for arbitrary nonce-dependent witness selections in a
# finite abstract episode. Fixed decoder only sees promoted witness.
count=0
for L in range(1,5):
    N=1<<L
    for h in range(L+1):
        M=1<<h
        # every possible decoder table at the small boundary, otherwise
        # a complete affine family and a nonlinear selection family.
        maps=product(range(N),repeat=M) if N**M<=100000 else (
            tuple((a*w*w+b*w+c)%N for w in range(M))
            for a,b,c in product(range(min(N,4)),repeat=3))
        for dec in maps:
            # best adversarial choice of promoted witness for each R
            good=sum(any(dec[w]==r for w in range(M)) for r in range(N))
            assert Fraction(good,N)<=Fraction(M,N)
            count+=1
# Width proof: fixed nonce power dominates even raw variable-name framing.
bounds=0
for p,F,wexp,b in product(range(1,18),range(1,18),range(1,5),range(2,7)):
    if b>=wexp+2:
        L=(p+F+2)**b
        m=(F+2)**wexp
        assert L>=2*(m+1)
        bounds+=1
print(f'{count} exact worst-case retained-state decoder tables; {bounds} nonce width cases passed')
