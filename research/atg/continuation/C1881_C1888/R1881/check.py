from itertools import product
import random,json
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
rng=random.Random(1881)

def val(f,w): return all(any(bool(w[abs(x)-1])==(x>0) for x in cl) for cl in f)
def words(n): return product((0,1), repeat=n)
def raw(f): return json.dumps(f,separators=(',',':')).encode()
def preimage(x,n): return tuple(tuple((j+1 if b==0 else -(j+1)) for j,b in enumerate(y)) for y in words(n) if y!=x)
def fallback(g,n):
    # Branch variable first; b=0 requires G, b=1 forces original vector all zero.
    return tuple((1,)+tuple((abs(x)+1 if x>0 else -(abs(x)+1)) for x in cl) for cl in g)+tuple((-1,-(i+2)) for i in range(n))
def less(f,w):
    n=len(w); sels=tuple(range(n+1,2*n+1)); g=list(f);g.append(sels)
    for i,s in enumerate(sels):
        if not w[i]: g.append((-s,)); continue
        g.append((-s,-(i+1)))
        for j in range(i): g.append((-s,(j+1) if w[j] else -(j+1)))
    return tuple(g)

certs=rejects=projected=ambient=oldkeys=0
for n in range(1,5):
    for _ in range(32):
        sk=Ed25519PrivateKey.generate();pk=sk.public_key()
        images=list(words(n));rng.shuffle(images)
        roster=[preimage(x,n) for x in images]
        target=roster[0];x=images[0]
        f=fallback(target,n);w=(1,)+(0,)*n;g=less(f,w)
        assert val(f,w)
        assert {z for z in words(n+1) if val(f,z)}=={(0,)+x,w}
        assert len(g)>max(map(len,roster)); assert raw(g) not in map(raw,roster)
        old=[sk.sign(raw(k)) for k in roster]
        for k,s in zip(roster,old):
            pk.verify(s,raw(k));oldkeys+=1
            try: pk.verify(s,raw(g))
            except InvalidSignature: rejects+=1
            else: raise AssertionError('old token on new exact literal')
        s=sk.sign(raw(g));pk.verify(s,raw(g));certs+=1
        sols=[z for z in words(2*(n+1)) if val(g,z)]
        assert sols;ambient+=1
        for z in sols:
            assert z[:n+1] == (0,)+x and val(target,z[1:n+1]);projected+=1
print(f'{certs} actual new Ed25519 minimum-query signatures; {oldkeys} actual old literal-signature checks; {rejects} rejected old signatures on new literal')
print(f'{ambient} ambient-satisfiable strict-minimum queries; {projected} exact projected hidden-preimage assignments')
print('Toy preimage permutation truth tables are exhaustive fixtures; finite standard controls have all ambient witnesses; omission and same-q global safety are the nonstandard conditional model theorem, not experimentally inferred.')
