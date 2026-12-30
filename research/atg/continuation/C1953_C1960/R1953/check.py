from itertools import product
import json,random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
rng=random.Random(1953)
def val(f,w):return all(any(bool(w[abs(x)-1])==(x>0) for x in cl) for cl in f)
def raw(f):return json.dumps(f,separators=(',',':')).encode()
def restrict(f,p):return f+tuple(((i+1) if b else -(i+1),) for i,b in enumerate(p))
def token(sk,f,nonce):return sk.sign(raw(f)+b'|'+nonce)
positive=negative=rawkeys=fresh=checks=0
for n in range(1,8):
    root=tuple((i,-i) for i in range(1,n+1))+((n+1,),)
    prefixes=list(product((0,1),repeat=n));children=[restrict(root,p+(0,)) for p in prefixes]
    assert len({raw(f) for f in children})==2**n
    for p,f in zip(prefixes,children):
        assert val(restrict(root,p),p+(1,));positive+=1
        assert all(not val(f,w) for w in product((0,1),repeat=n+1));negative+=1
    rawkeys+=len(children)
    for _ in range(12):
        sk=Ed25519PrivateKey.generate();pk=sk.public_key()
        N=rng.randrange(len(children));old=rng.sample(children,N)
        oldset={raw(f) for f in old};candidate=next(f for f in children[:N+1] if raw(f) not in oldset)
        fresh+=1
        for f in old:
            R=rng.randbytes(8);s=token(sk,f,R);pk.verify(s,raw(f)+b'|'+R);checks+=1
            try:pk.verify(s,raw(candidate)+b'|'+R)
            except InvalidSignature:pass
            else:raise AssertionError('wrong literal accepted')
        X=rng.randrange(8,40);R=rng.randbytes(X+1);s=token(sk,candidate,R);pk.verify(s,raw(candidate)+b'|'+R);checks+=1
        assert len(R)>X
print(f'{positive} genuine positive prefixes; {negative} genuinely false zero-child restrictions; {rawkeys} distinct literal branch keys')
print(f'{fresh} fresh-prefix selections against explicit old rosters; {checks} actual Ed25519 signature verifications')
print('Toy nonce thresholds and literal signatures validate structure only; actual nonstandard absence and fresh-source result use R1929/ROOT1943 proof.')
