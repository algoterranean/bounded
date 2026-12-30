from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import random,json,math
rng=random.Random(1929)
def val(f,w):return all(any(bool(w[abs(x)-1])==(x>0) for x in c) for c in f)
def raw(f):return json.dumps(f,separators=(',',':')).encode()
def msg(f,R):return raw(f)+b'|'+R.to_bytes(4,'big')
rosters=passes=positive=negative=trials=verified=0
for _ in range(48):
    roster=[]
    for j in range(8):
        f=tuple(tuple(rng.choice((-1,1))*rng.randint(1,3) for _ in range(rng.randint(1,4))) for _ in range(rng.randint(1,8)))
        roster.append(f)
    sk=Ed25519PrivateKey.generate();pk=sk.public_key()
    initial=[(rng.randrange(1<<32),None) for _ in roster]
    initial=[(R,sk.sign(msg(f,R))) for f,(R,_) in zip(roster,initial)]
    for f,(R,tok) in zip(roster,initial):pk.verify(tok,msg(f,R));verified+=1
    marked={};descriptors=range(5)
    while True:
        passes+=1;new=False
        for d in descriptors:
            for r in range(24):
                trials+=1
                # Random improvement strategy, last descriptor exhausts toy raw inputs.
                candidates=[(rng.randrange(len(roster)),tuple(rng.randrange(2) for _ in range(3)))] if d<4 else [(i,w) for i in range(len(roster)) for w in product((0,1),repeat=3)]
                witness=next(((i,w) for i,w in candidates if i not in marked and val(roster[i],w)),None)
                if witness:
                    i,w=witness
                    for h,f in enumerate(roster):
                        if f==roster[i]: marked[h]=w
                    new=True;break
            if new:break
        if not new:break
    for i,f in enumerate(roster):
        if i in marked: assert val(f,marked[i]);positive+=1
        else:
            assert not any(val(f,w) for w in product((0,1),repeat=3))
            R,tok=initial[i];pk.verify(tok,msg(f,R));verified+=1;negative+=1
    rosters+=1
# finite dominance guards on precision tuples chosen newest first (toy computable descriptor functions)
checks=0
for _ in range(30):
    s=4; bounds=[rng.randint(1,10) for _ in range(s)]; offsets=[rng.randint(0,7) for _ in range(s)];ks=[0]*s
    for i in reversed(range(s)):
        ks[i]=max(bounds[i],sum(ks[i+1:])+offsets[i]+1)
    assert all(ks[i]>=bounds[i] and ks[i]>=sum(ks[i+1:])+offsets[i] for i in range(s));checks+=s
# Tail bound (1-p)^T <= exp(-Tp) for sample pass; exact small numerical values.
tails=0
for n in range(3,15):
    for k in range(1,5):
        p=n**(-k/2);T=n**k
        assert T*math.log1p(-p)<=-T*p+1e-8;tails+=1
print(f'{rosters} adaptive signed-pack optimizers, {passes} passes, {trials} trial attempts, {positive} positive rows, {negative} genuine retained negative rows, {verified} real signature verifications')
print(f'{checks} reverse-dominance guard checks, {tails} conditional sample tail-bound checks')
print('Toy raw CNFs contain only 3 vars; actual optimizer may use arbitrary fixed feasible plans, and cryptographic/model arguments are external proofs.')
