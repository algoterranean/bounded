from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
import hashlib

def frame(*fields):
    return b''.join(len(f).to_bytes(4,'big') + f for f in fields)

def binary(n):
    return n.to_bytes(max(1,(n.bit_length()+7)//8),'big')

def msg(kind, bound, digest):
    return frame(bytes([kind]), binary(bound), digest)

def valid(pk, m, s):
    try:
        pk.verify(s,m)
        return True
    except InvalidSignature:
        return False

# Genuine signatures on explicit compact tagged messages, and a tiny checked
# reflection predicate. Deliberately not the full marked Cook native compiler.
q = Ed25519PrivateKey.generate()
child = Ed25519PrivateKey.generate()
g = b'T'
w = b'1'
s = child.sign(g)
assert valid(child.public_key(),g,s) and (g,w)==(b'T',b'1')
checks=0
for width in [256, 4096, 65536, 1048576]:
    B=b'B'*width
    k=child.public_key().public_bytes_raw()
    raw_K=frame(b'K',k,B)
    digest=hashlib.sha256(raw_K).digest()
    m=msg(1,len(B),digest)
    sigma=q.sign(m)
    assert valid(q.public_key(),m,sigma)
    assert len(g)<=len(B)
    assert len(m)<100 and len(sigma)==64
    # Even forced identical digest cannot evade the explicit bound.
    for small in range(128):
        assert not valid(q.public_key(),msg(1,small,digest),sigma)
        assert not valid(q.public_key(),msg(0,small,digest),sigma)
        checks+=2
    assert not valid(q.public_key(),msg(0,len(B),digest),sigma)
    checks+=1
print(f'4 actual large carriers; {checks} compact-label separation signature controls')
