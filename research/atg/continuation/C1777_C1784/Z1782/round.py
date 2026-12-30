"""Actual capped recurrence, physical carrier and signature framing checks."""
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

def up(b,L):
    assert b>=2 and L>=b
    j,t=0,b
    while t<=L:
        t*=t;j+=1
    return j,t

def down(b,W):
    if W<b:return None
    j,t=0,b
    while t<=W//t:
        t*=t;j+=1
    return j,t

def subpower(b,W,j):
    r=down(b,len(W))
    if r is None or not 0<=j<=r[0]:return None
    t=b
    for _ in range(j):
        assert t<=len(W)//t
        t*=t
    return bytes([1])*t

def key(f,j):
    s=j.to_bytes(max(1,(j.bit_length()+7)//8),'big')
    return len(f).to_bytes(4,'big')+f+len(s).to_bytes(4,'big')+s

checks=0
for b in range(2,36):
    for L in range(b,20000,37):
        j,t=up(b,L)
        assert L<t<=L*L and t==pow(b,1<<j)
        r=down(b,L)
        assert r[0]==j-1 and r[1] <= L
        checks+=1
print(checks,'arithmetic strict rounding/capped-down checks')
sk=Ed25519PrivateKey.generate();pk=sk.public_key();physical=bits=sigs=0
for b in range(2,15):
    for N in (32,128,512,4096,16384):
        W=bytes([0])*N;J,T=down(b,N)
        for j in range(J+1):
            t=subpower(b,W,j)
            assert len(t)==pow(b,1<<j) and all(t)
            assert down(b,len(t))==(j,len(t))
            f=b'raw-key-fixture';s=sk.sign(key(f,j));pk.verify(s,key(f,j))
            try: pk.verify(s,key(f,j+1))
            except Exception: pass
            else: raise AssertionError('altered index accepted')
            physical+=1;bits+=len(t);sigs+=1
        assert subpower(b,W,J+1) is None
print(physical,'actual carrier reconstructions,',bits,'bytes;',sigs,'signature-index mutation rejects')
