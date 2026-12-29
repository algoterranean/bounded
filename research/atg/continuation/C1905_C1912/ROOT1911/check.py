from itertools import product
from random import Random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import json
rng=Random(1911)
def valid(F,w):return all(any(bool(w[abs(l)-1])==(l>0) for l in C) for C in F)
def G(R):return ((1,),(-1,),*((i+2 if b else -(i+2),) for i,b in enumerate(R)))
F0=((1,),(-1,), (10,))
# B represented as a distinct tagged existential constraint in this finite
# control; full Cook encoding is in the paper-level proof, not this test.
B=('debt', 'F0','next=G(nonce)')
def msg(F,R):return json.dumps((F,R),separators=(',',':')).encode()
def rec(sk,F,R):return F,R,sk.sign(msg(F,R))
def check(pk,d):
    F,R,c=d
    try:pk.verify(c,msg(F,R));return True
    except Exception:return False
def Bcheck(pk,d,e):
    return d[0]==F0 and e[0]==G(d[1]) and check(pk,d) and check(pk,e)
branches=oldtotal=adaptive=collisions=0
allR=list(product((0,1),repeat=6))
assert len({G(R) for R in allR})==len(allR)
assert all(not valid(G(R),w) for R in allR for w in product((0,1),repeat=7))
for _ in range(160):
    sk=Ed25519PrivateKey.generate();pk=sk.public_key()
    old=list(rng.sample(allR,rng.randrange(1,16)))
    R=next(a for a in allR if a not in old)
    # Actual old blocked model has only debt signature; branches add a
    # nonce for F0 plus authentically signed old fixed contradiction keys.
    olddebt=rec(sk,B,(0,))
    d=rec(sk,F0,R)
    regs=[rec(sk,G(r),(1,0,1)) for r in old]
    assert check(pk,olddebt) and check(pk,d) and all(check(pk,e) for e in regs)
    assert all(not Bcheck(pk,d,e) for e in regs)
    e=rec(sk,G(R),(1,0,1))
    assert Bcheck(pk,d,e) # new hypothetical signed message causes real joint debt.
    assert e[0] not in [x[0] for x in regs]
    # Every signed record is exact-literal verified; no actual issuer queried e.
    oldtotal+=len(old);branches+=1;adaptive+=1
print('PASS',branches,'static branches;',oldtotal,'genuine old target signatures;',adaptive,'adaptive debt conflicts;',len(allR),'injective contradiction markers')
    # (Separate test below uses signature-only messages and public old words.)
def sign_lit(sk,F): return sk.sign(json.dumps(F,separators=(',',':')).encode())
def ver_lit(pk,F,s):
    try:pk.verify(s,json.dumps(F,separators=(',',':')).encode());return True
    except Exception:return False
def sig_marker(s):return ('contradiction-with-exact-signature-marker',s.hex())
for _ in range(96):
    sk=Ed25519PrivateKey.generate(); pk=sk.public_key()
    old=[bytes(rng.randrange(256) for _ in range(64)) for j in range(5)]
    assert all(not ver_lit(pk,F0,s) for s in old)
    sig=sign_lit(sk,F0);assert ver_lit(pk,F0,sig)
    fixes=[(sig_marker(s),sign_lit(sk,sig_marker(s))) for s in old]
    assert all(ver_lit(pk,F,s) for F,s in fixes)
    assert sig_marker(sig) not in [F for F,s in fixes]
    assert ver_lit(pk,sig_marker(sig),sign_lit(sk,sig_marker(sig)))
print('PASS 96 signature-indexed no-nonce branches; old verifying-word exclusion and actual adaptive target distinct')
