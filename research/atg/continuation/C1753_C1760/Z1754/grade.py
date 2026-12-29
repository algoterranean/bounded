"""Arithmetic/actual-token controls, not a cryptographic proof or full native checker."""
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from hashlib import sha256
from random import Random
rng=Random(1754)
sk=Ed25519PrivateKey.generate()
pk=sk.public_key()
def framed(f,r,c):
    rs=r.to_bytes((r.bit_length()+7)//8,'big')
    return len(f).to_bytes(4,'big')+f+len(rs).to_bytes(4,'big')+rs+sha256(len(c).to_bytes(8,'big')+c).digest()
for b in range(1,513):
    r=2**b-1
    k=0
    while r>1:
        s=r//2
        assert s>0 and s<r and 2*s<=r
        r=s;k+=1
    assert k==b-1
    assert r==1
print('512 halving chains (130816 strict steps)')
checks=swells=maxsize_guard=0
for _ in range(96):
    f=b'fixture-UNSAT'
    sizes=[rng.randrange(64,8192) for _ in range(10)]
    grades=[2**(10-i) for i in range(10)]
    records=[]
    for sz,r in zip(sizes,grades):
        c=rng.randbytes(sz)
        m=framed(f,r,c)
        sig=sk.sign(m)
        pk.verify(sig,m)
        records.append((r,c,m,sig))
    cap=max(sizes)
    for (r,c,m,sig),(s,d,mm,ss) in zip(records,records[1:]):
        assert 2*s<=r and max(len(c),len(d))<=cap
        pk.verify(ss,mm)
        checks+=1
        if len(d)>len(c): swells+=1
        new=rng.randbytes(rng.randrange(1,len(d)+1))
        assert len(new)<=len(d)<=cap
        maxsize_guard+=1
    for r,c,m,sig in records:
        bad=framed(f,r+1,c)
        try: pk.verify(sig,bad)
        except Exception: pass
        else: raise AssertionError('mutated rank accepted')
print(f'{checks} graded inherited switches; {swells} increase proof size; {maxsize_guard} new-proof caps; 960 signed-grade mutation rejects')
