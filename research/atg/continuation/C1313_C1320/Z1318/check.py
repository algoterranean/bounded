"""Finite abstract tests of adaptive hidden-label cut and affine output-fiber enumeration.
Not native source or proof extraction replay."""
import random
from itertools import product
rng=random.Random(1318)
def menu(state):
    # possible compact labels depend on visible prior choices
    return range(1+(state%4))
def step(state,label):
    # arithmetic visible successor (deterministic head-probe stand-in)
    return (state*7+label*13+(state//3)%11)%127
def expanded(s,n):
    states={s}
    for _ in range(n):
        states={step(t,l) for t in states for l in menu(t)}
    return states
checks=0
for s in range(127):
    for n in range(8):
        cover=expanded(s,n)
        for _ in range(12):
            actual=s
            for _ in range(n):
                actual=step(actual,rng.choice(list(menu(actual))))
            assert actual in cover
            checks+=1
print("adaptive compact label controls",checks)

checks=0
for b in range(9):
    for _ in range(60):
        N=rng.randrange(20,100)
        offset=rng.getrandbits(N)
        basis=[rng.getrandbits(N) for _ in range(b)]
        def decode(bits):
            x=offset
            for s,v in zip(bits,basis):
                if s:x^=v
            return x
        genuine=[rng.randrange(2) for _ in range(b)]
        actual=decode(genuine)
        assert actual in {decode(bits) for bits in product((0,1), repeat=b)}
        checks+=1
print("affine output-cut controls",checks)
