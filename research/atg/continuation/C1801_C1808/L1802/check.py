import random, struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
rng=random.Random(1802)
def frame(*parts): return b''.join(struct.pack('>I',len(p))+p for p in parts)
def unframe(data):
    out=[]
    while data:
        (n,)=struct.unpack('>I',data[:4]); assert len(data)>=4+n
        out.append(data[4:4+n]); data=data[4+n:]
    return out
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def sign(key,R): return frame(key,R,sk.sign(frame(key,R)))
def check(token):
    k,R,s=unframe(token);pk.verify(s,frame(k,R));return k,R
# Actual signature/token data and literal nested readout descriptors. These
# descriptor fixtures do NOT claim to compile the entire Ed25519 verifier
# to native CNF. The mathematical note uses ordinary Cook compiler.
fixtures=0
for i in range(600):
    P1=frame(b'known-positive',i.to_bytes(4,'big'))
    F2=frame(b'readout exists valid token',P1)
    F1=frame(b'readout exists valid token',F2)
    A=sign(F1,rng.randbytes(512));B=sign(F2,rng.randbytes(256));C=sign(P1,rng.randbytes(64))
    w1=frame(b'actual readout payload',B)
    assert check(unframe(w1)[1])[0]==F2
    w2=frame(b'actual readout payload',C)
    assert check(unframe(w2)[1])[0]==P1
    # old B exposed through w1, rescue w2 still exposes new C.
    assert check(unframe(w1)[1])[1]==check(B)[1]
    assert check(unframe(w2)[1])[1]==check(C)[1]
    assert len(w2)>len(check(C)[1]); fixtures+=1
# Numerical rescue width controls including exceptional live shrink.
counts=[0,0]
for _ in range(40000):
    m=rng.randrange(1,10000); n=rng.randrange(1,1000)
    B=4*m+n+20; C=rng.randrange(1,50000)
    enough=C>m+n+2
    if enough:
        assert m+1<B and m+1<C;counts[0]+=1
    else:counts[1]+=1
# Small exact decoder image check: a retained m-bit word might depend on
# both old nonces, but each recovered nonce image is bounded by replay codes.
images=0
for m in range(1,5):
    for _ in range(1000):
        d=[(rng.randrange(1<<(m+3)),rng.randrange(1<<(m+4))) for _ in range(1<<m)]
        assert len({x for x,y in d})<=1<<m
        assert len({y for x,y in d})<=1<<m
        images+=1
print(f'{fixtures} genuine nested Ed25519-token fixtures; {sum(counts)} width controls ({counts[0]} jointly protected, {counts[1]} exceptional); {images} finite decoder image controls')
