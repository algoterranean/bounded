"""Finite actual-signature proof-sort/length-guard fixture.
Proof certificates are padded mock checked objects; not the full oracle checker."""
from hashlib import sha256
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from random import Random
r=Random(1747)
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
F=b'fixed contradictory marked raw fixture'
C0=b'checked local contradiction'
def frame(C):return len(C).to_bytes(8,'big')+C
def digest(C):return sha256(frame(C)).digest()
def msg(F,h):return len(F).to_bytes(8,'big')+F+h
issued={};tokens=[]
for n in (2,3,4,5,8,10):
    for j in range(1,7):
        N=max(len(C0),n**j)
        C=C0+bytes(N-len(C0));h=digest(C)
        s=sk.sign(msg(F,h));pk.verify(s,msg(F,h))
        issued.setdefault((F,h),C)
        tokens.append((n,j,F,h,s,N))
def decode(F,h,s):
    pk.verify(s,msg(F,h));return issued[(F,h)]
def carrier(C):return bytes([1])*len(C)
def guarded(parent,child,budget):
    return len(child)<=len(budget)<len(parent)
fits=reject=majorant=0
for n,j,f,h,s,N in tokens:
    C=decode(f,h,s);B=carrier(C)
    assert len(B)==N and digest(C)==h
    parent=C+b'!'
    assert guarded(parent,C,B);fits+=1
    assert not guarded(C,C,B);reject+=1
    if len(C)>0:assert not guarded(parent,C,B[:-1]);reject+=1
    # every token payload obeys the same exact-message/digest signature size.
    assert len(h)+len(s)==96
    if N>n**2:majorant+=1
print('actual proof-bound signed tokens',len(tokens),'guarded carrier successes',fits,
      'equal/short-budget guard rejects',reject,'proofs exceeding sample n^2 bound',majorant,
      'fixed digest+signature bytes',96)
