from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
import random,json
rng=random.Random(1897)

def raw(f):return json.dumps(f,separators=(',',':')).encode()
F=((1,),(-1,)); P=((1,),); G=((1,),(-1,),(1,-1))
f,p,g=map(raw,(F,P,G))
def sat(cnf,w):return all(any(bool(w[abs(x)-1])==(x>0) for x in cl) for cl in cnf)
assert not any(sat(F,w) for w in [(0,),(1,)]) and sat(P,(1,))
def sign(sk,weak,m):
    token=sk.sign(m)
    return token+sk.sign(p) if weak and m==f else token
def valid(pk,weak,m,s):
    try:
        if weak and m==f:
            if len(s)!=128:return False
            pk.verify(s[:64],m);pk.verify(s[64:],p);return True
        if len(s)!=64:return False
        pk.verify(s,m);return True
    except InvalidSignature:return False
weak=strong=projection=rejection=0
for _ in range(128):
    sk=Ed25519PrivateKey.generate();pk=sk.public_key()
    old=sign(sk,True,g);assert valid(pk,True,g,old)
    assert not valid(pk,True,f,old);rejection+=1
    normal=sign(sk,False,f);assert valid(pk,False,f,normal);strong+=1
    assert not valid(pk,True,f,normal);rejection+=1
    new=sign(sk,True,f);assert valid(pk,True,f,new);weak+=1
    assert valid(pk,True,p,new[64:]);projection+=1
    assert not valid(pk,True,p,old);rejection+=1

# Exhaustively count frozen guessing outputs, even if witness is selected after nonce.
trials=states=bad=0
for witness_bits in range(1,6):
    fixed_margin=5;nonce_bits=witness_bits+fixed_margin
    for _ in range(30):
        # fixed arbitrary frozen map; no cryptographic property is needed
        outputs=[rng.randrange(1<<nonce_bits) for _ in range(1<<witness_bits)]
        actual=sum(1 for R in range(1<<nonce_bits) if any(guess==R for guess in outputs))
        assert actual <= (1<<witness_bits)
        assert actual*(1<<fixed_margin) <= (1<<nonce_bits)
        trials+=1;states+=1<<nonce_bits;bad+=actual
print(f'{weak} actual weak special signatures, {strong} strong signatures, {projection} direct positive-signature projections, {rejection} forbidden-format/cross-message rejects')
print(f'{trials} frozen bounded-witness maps, {states} exhaustive nonce choices, {bad} exact same-nonce possibilities')
print('Finite wrapper and range controls are actual structural tests; ordinary EUF and nonstandard model steps are paper-level arguments.')
