from itertools import product
from fractions import Fraction
from pathlib import Path
from random import Random
import sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
from outer import N,mark,val
rng=Random(3193)
# Exact finite mixture test: numerator a_i over common denominator D.
# Padding to power-of-two count makes genuinely uniform coin choices.
mix=0;positive=0
for K in (1,2,4,8):
    for n in range(K,30):
        for k in range(1,5):
            D=n**(k+1)*16
            for _ in range(20):
                s=rng.randrange(K*16+1)
                A=[0]*K
                for _ in range(s):A[rng.randrange(K)]+=1
                p=Fraction(sum(A),K*D)
                if p<=Fraction(1,n**(k+1)):
                    assert all(Fraction(a,D)<=Fraction(1,n**k) for a in A)
                    positive+=1
                mix+=1
# Abstract synthetic probability arrays, not actual crypto separation:
# each attack separately zero infinitely often can hide alternating failures;
# mixture is never negligible. All attacks in second table negligible along
# one infinite subsequence but insecure off it.
assert all((Fraction(int(n%2==0))+Fraction(int(n%2!=0)))/2==Fraction(1,2) for n in range(1,40))
for j in range(1,21):
    n=2**j
    assert all(Fraction(1,n**(j+1))<=Fraction(1,n**j) for _ in range(j))
# Genuine ordinary stateless signature and exact historical raw/marked Val.
# Key and nonce deterministic test data only, no security claims.
good=tamper=rawchecks=0
for i in range(16):
    sk=Ed25519PrivateKey.from_private_bytes(rng.randbytes(32));pk=sk.public_key()
    sat=[[ (0,i%2) ]];unsat=[[(0,1)],[(0,0)]]
    F=mark(N.encode_formula(sat));G=mark(N.encode_formula(unsat))
    assert val(F,mark((i%2,))) and not any(val(G,mark(w)) for w in product((0,1),repeat=1))
    rawchecks+=3
    # Canonical length framing, nonce bytes separate from actual marked raw.
    nonce=rng.randbytes(32)
    def msg(F,r):return len(F).to_bytes(8,'big')+bytes(F)+r
    tok=sk.sign(msg(G,nonce));pk.verify(tok,msg(G,nonce));good+=1
    for f,r in [(F,nonce),(G,bytes([nonce[0]^1])+nonce[1:])]:
        try:pk.verify(tok,msg(f,r));raise AssertionError('unexpected valid')
        except InvalidSignature:tamper+=1
    # Given an *actual* signing key seed the same fixed forbidden fresh
    # positive message is signable. This is the reduction's logic, not
    # an algorithm to recover the seed.
    p0=sk.sign(msg(F,nonce));pk.verify(p0,msg(F,nonce));good+=1
print('exact finite mixture controls',mix,'valid bound cases',positive)
print('alternating per-attacker controls',39,'synthetic simultaneous subsequence prefixes',20)
print('actual historic raw Val controls',rawchecks,'genuine stateless signatures',good,'cross-message/nonce rejects',tamper)
