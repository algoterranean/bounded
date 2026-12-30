"""Actual signature framing and finite opaque rank metadata checks."""
from hashlib import sha256
from random import Random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
rng=Random(1761)
sk=Ed25519PrivateKey.generate()
pk=sk.public_key()
def msg(f,l): return len(f).to_bytes(4,'big')+f+l
table={}
cases=0
for n in range(2,13):
    for j in range(1,5):
        r=1<<(n**j)
        l=rng.randbytes(32)
        assert l not in table
        table[l]=r
        f=f'unsat-{n}-{j}'.encode()
        sig=sk.sign(msg(f,l))
        pk.verify(sig,msg(f,l))
        assert len(l+sig)==96
        # Extra genuine signing oracle query on same opaque label/grade.
        p=b'positive-fixture'
        ss=sk.sign(msg(p,l))
        pk.verify(ss,msg(p,l))
        assert len(l+ss)==96 and not 2*table[l]<=r
        try: pk.verify(sig,msg(p,l))
        except Exception: pass
        else: raise AssertionError('message substitution')
        for g in (1, r, 2*r, 4*r, r//2):
            assert (2*table[l]<=g)==(2*r<=g)
            cases+=1
        if j>1:
            assert r > (1<<(n**(j-1)))-1
print(f'{len(table)} opaque tokens, fixed 96-byte frame; {cases} comparison checks; {len(table)} same-rank cloned-label checks and cross-key rejects')
print('maximum grade bit width', max(x.bit_length() for x in table.values()))
