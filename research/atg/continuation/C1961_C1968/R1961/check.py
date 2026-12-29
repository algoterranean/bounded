from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import random,json
rng=random.Random(1961)
def words(n):return product((0,1),repeat=n)
def val(f,w):return all(any(bool(w[abs(x)-1])==(x>0) for x in c) for c in f)
def raw(f):return json.dumps(f,separators=(',',':')).encode()
def less(f,w):
    n=len(w);g=list(f);ss=tuple(range(n+1,2*n+1));g.append(ss)
    for i,s in enumerate(ss):
        if not w[i]:g.append((-s,));continue
        g.append((-s,-(i+1)))
        for j in range(i):g.append((-s,j+1 if w[j] else -(j+1)))
    return tuple(g)
def lift(z,w):
    j=next(i for i,(a,b) in enumerate(zip(z,w)) if a!=b)
    assert z[j]==0 and w[j]==1
    return z+tuple(int(i==j) for i in range(len(w)))
raws=assignments=normed=positives=negatives=revisions=verified=smaller=0
for _ in range(75):
    core=3;free=rng.randint(3,7);n=core+free
    f=tuple(tuple(rng.choice((-1,1))*rng.randint(1,core) for _ in range(rng.randint(1,3))) for _ in range(rng.randint(1,9)))+tuple((j,-j) for j in range(core+1,n+1))
    W=[w for w in words(n) if val(f,w)];assignments+=1<<n
    norm=lambda w:w[:core]+(0,)*free
    C={norm(w) for w in W};normed+=len(C)
    assert len(C)<=2**core and all(val(f,norm(w)) and norm(w)<=w for w in W)
    sk=Ed25519PrivateKey.generate();pk=sk.public_key();w=None;removed=[];count=0
    while True:
        G=f if w is None else less(f,w)
        nonce=rng.randbytes(32);msg=raw(G)+b'|'+nonce;sig=sk.sign(msg);pk.verify(sig,msg);verified+=1
        # Diagnostic future plans: deliberately choose worst-case next canonical step.
        avail=[z for z in W if w is None or z<w]
        if not avail:
            if w is None:negatives+=1;assert not W
            else:positives+=1;assert w==min(W)
            break
        z=max(avail)
        if w is not None: assert val(G,lift(z,w));smaller+=1
        nw=norm(z);assert val(f,nw) and (w is None or nw<w)
        removed.append((msg,sig));w=nw;count+=1;revisions+=1
    assert count<=len(C);raws+=1
print(f'{raws} actual raw CNFs, {assignments} exhaustive witness checks, {normed} canonical image entries')
print(f'{positives} certified-minimum candidates, {negatives} negative raw cases, {revisions} strict normalized revisions, {smaller} genuine strict-less projections, {verified} Ed25519 verifications')
# Finite worst-case final-factor range includes selected ordinal and bounded final witness.
rangechecks=0
for m in range(1,6):
    K=1<<m;h=5;L=2*m+h+1
    # fixed arbitrary map of final witness and ordinal, independent of earlier hidden nonce
    outcomes={rng.randrange(1<<L) for w in range(1<<m) for ordinal in range(K+1)}
    assert len(outcomes)*(1<<h)<=(1<<L);rangechecks+=1
print(f'{rangechecks} frozen final witness+ordinal range-count checks')
print('Toy finite formulas and worst-next descent illustrate the canonical bound; standard sampling/security/model arguments are external paper proofs.')
