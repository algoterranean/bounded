from itertools import product
from random import Random

rng = Random(1743)
count = 0
for c,b,s,J in product(range(6), range(1,6), range(1,6), range(1,10)):
    K = max(c+2, b+c+2, s+1+c+2)+1
    R = 2**J
    # extra n^R framing absorbed by +2 in doubled lower-rank account
    assert (K+c+2)*R < 2*K*R
    assert (b+c+2)*R < K*R
    assert (1+c+2)*R < K*R
    assert (s+1+c+2)*R < K*R
    count += 1

def span(cols):
    basis = {}
    for col in cols:
        while col:
            k = col.bit_length()-1
            if k in basis:
                col ^= basis[k]
            else:
                basis[k] = col
                break
    out = {0}
    for v in basis.values():
        out |= {x ^ v for x in out}
    return out

affine_checks = 0
for m in range(1,10):
    for d in range(1,10):
        for _ in range(20):
            cols = [rng.randrange(2**d) for __ in range(m)]
            shift = rng.randrange(2**d)
            direct = set()
            for bits in product((0,1), repeat=m):
                x = shift
                for bit,col in zip(bits,cols):
                    if bit: x ^= col
                direct.add(x)
            expected = {shift ^ x for x in span(cols)}
            assert direct == expected
            assert len(direct) & (len(direct)-1) == 0
            affine_checks += 1

lex_tests = 0
for dims in ((2,3,4),(3,4,6),(2,2,2,3)):
    states = list(product(*(range(x) for x in dims)))
    for i,state in enumerate(states):
        for j in range(len(dims)):
            if state[j]+1 >= dims[j]: continue
            for tail in product(*(range(x) for x in dims[j+1:])):
                nxt = state[:j]+(state[j]+1,)+tail
                assert states.index(nxt)>i
                lex_tests += 1
print(f'geometric exponent checks={count}; exact affine image checks={affine_checks}; mixed-radix transitions={lex_tests}')
