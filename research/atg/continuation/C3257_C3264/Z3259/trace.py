"""Concrete native Val controls with a restricted witness family.
Toy Ed25519 retention counterexample: not a cryptographic attack on EUF
or an implementation of the full R1929 model."""
from pathlib import Path
import sys,itertools
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def internal(p,i):
    F=N.encode_formula([[(0,True)]])
    a=(1,)
    assert N.raw_verify(F,a) # ALL query rows ambient SAT
    return a if p[i] else None

def runs(p,l,r,trace=()):
    if r==l+1:yield trace,l,r;return
    m=(l+r)//2
    w=internal(p,m)
    if w is not None:yield from runs(p,m,r,trace+((m,1),))
    yield from runs(p,l,m,trace+((m,0),))
cases=profiles=omitted=0
for d in (1,2,3):
    t=1<<d
    for b in itertools.product((0,1),repeat=t-1):
        p=(1,)+b+(0,)
        rs=list(runs(p,0,t))
        # Lex compare reply bits only, not the query indices.
        trace,l,r=max(rs,key=lambda z:tuple(b for _,b in z[0]))
        assert r==l+1 and p[l] and not p[r]
        assert all(bool(p[m])==bool(b)for m,b in trace)
        assert N.raw_verify(N.encode_formula([[(0,True)]]),(1,))
        cases+=1;profiles+=len(rs);omitted+=sum(not b for _,b in trace)

# Encode an entire genuinely issued OLD signed token into tautological
# literal-order padding of a NEW retained contradictory raw formula.
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
sk=Ed25519PrivateKey.from_private_bytes(bytes(range(32)))
pk=sk.public_key()
raw0=N.encode_formula([[(0,True)]])
nonce=bytes(range(32,64))
msg=bytes(raw0)+nonce
sig=sk.sign(msg);pk.verify(sig,msg)
payload=nonce+sig
bits=tuple((x>>j)&1 for x in payload for j in range(8))
positive=[(0,True),(0,False)];negative=list(reversed(positive))
base=[[(0,True)],[(0,False)]]
F=N.encode_formula(base+[positive if b else negative for b in bits])
# New F is genuine UNSAT independent of encoded token; exact raw order
# is observable and fixed clause lengths permit direct FP extraction.
assert all(not N.raw_verify(F,(a,))for a in (0,1))
prefix=N.encode_formula(base)
h=len(N.encode_formula([positive]))
a0=N.encode_formula([negative]);a1=N.encode_formula([positive])
retry=[]
for j in range(len(bits)):
    c=F[len(prefix)+j*h:len(prefix)+(j+1)*h]
    assert c in (a0,a1);retry.append(int(c==a1))
recovered=bytes(sum(retry[i+j]<<j for j in range(8))
                for i in range(0,len(retry),8))
assert recovered==payload
pk.verify(recovered[32:],bytes(raw0)+recovered[:32])
assert N.raw_verify(raw0,(1,))
print('restricted native internal traces',cases,'feasible profiles',profiles,
      'ambient-positive omitted NO rows',omitted)
print('literal preserved token bytes',len(recovered),'tautological clauses',len(bits),
      'old signature valid and positive witness, new raw genuine negative')
