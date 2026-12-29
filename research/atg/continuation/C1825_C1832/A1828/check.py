from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
# Actual signature verification on explicit framed messages. Tiny predicate K
# is checked by projection; this is not the full marked Cook/native compiler.
def frame(*xs):
    return b''.join(len(x).to_bytes(4,'big')+x for x in xs)
def refl(k, b):
    return frame(b'reflection', k, b)
def val_f(f, w):
    return len(w)==1 and w[0]==1 and f.startswith(b'T')
q = Ed25519PrivateKey.generate()
children = [Ed25519PrivateKey.generate() for _ in range(5)]
keys=[x.public_key().public_bytes_raw() for x in children]
cap=5
count=0
for width in range(2,20):
    for bound in range(1,width):
        for size in range(1,bound+1):
            f=b'T'+b'0'*(size-1)
            b=b'B'*bound
            k=children[(size+bound)%5]
            idx=(size+bound)%5
            s=k.sign(f)
            msg=refl(keys[idx],b)
            sig=q.sign(msg)
            q.public_key().verify(sig,msg)
            k.public_key().verify(s,f)
            assert len(f)<=len(b) and val_f(f,b'\x01')
            # The assembled pair is the actual unsafe reflection projection:
            witness=(f,s,b'\x01')
            assert len(witness[0])<=bound and val_f(witness[0],witness[2])
            assert size*(cap+1)+cap < width*(cap+1)
            count+=1
print(f'{count} actual signed reflection projection controls')
count=0
for w,b,w2,r,r2 in product(range(1,20),range(20),range(20),range(6),range(6)):
    if b<w and w2<=b:
        assert w2*6+r2<w*6+r
        count+=1
print(f'{count} strict-reflection lex rank controls')
