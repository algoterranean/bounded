"""Finite exact native raw keys + real signatures: retention bookkeeping, not a cryptographic proof."""
import sys,itertools,random
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
from packed_q import N
rng=random.Random(3047)
sk=Ed25519PrivateKey.from_private_bytes(bytes(range(32))); pk=sk.public_key()
def frame(f,n):return len(f).to_bytes(8,'big')+f+len(n).to_bytes(8,'big')+n
def issue(f):
    n=rng.getrandbits(128).to_bytes(16,'big'); return (f,n,sk.sign(frame(f,n)))
def verify(t):
    f,n,s=t; pk.verify(s,frame(f,n)); return True
F=[bytes(N.encode_formula([[(0,True)],[(0,False)]])),
   bytes(N.encode_formula([[(0,True)],[(1,False)]])),
   bytes(N.encode_formula([[(1,False)],[(1,True)]])),
   bytes(N.encode_formula([[(0,False)]])),
   bytes(N.encode_formula([[(1,True)],[(0,True)]])),
   bytes(N.encode_formula([[(0,True)],[(0,False)],[(1,True)]]))]
assert len(set(F))==6
allw=[x for k in range(3) for x in itertools.product((False,True),repeat=k)]
truth={f:any(N.raw_verify(f,x) for x in allw) for f in F}
assert sum(truth.values())==3
visible={}; pos={}; issued=[]; hidden=[]; actual=0; reused=0; stages=0
for r in range(32):
    roster=[rng.choice(F) for _ in range(10)]
    if r==0: roster+=F
    new={}
    for f in roster:
        if f in visible: reused+=1
        elif f in pos: pass
        elif f not in new:
            new[f]=issue(f); issued.append(new[f]); assert verify(new[f]); actual+=1
    # Multiple virtual token queries remain private even for already retained keys.
    for f in roster[:4]:
        t=issue(f); issued.append(t); hidden.append(t); assert verify(t); actual+=1
    for f,t in new.items():
        if truth[f]:
            pos[f]=next(x for x in allw if N.raw_verify(f,x))
            hidden.append(t)
        else:
            assert f not in visible
            visible[f]=t
    for f in roster:
        assert (f in pos) != (f in visible)
        if f in pos: assert N.raw_verify(f,pos[f])
        else: assert verify(visible[f]); actual+=1
    stages+=1
assert len(visible)==3
assert len({(t[0],t[1]) for t in issued})==len(issued)
assert all(t not in visible.values() for t in hidden)
# Every accepted issued pair belongs to exactly one of retained and stripped categories.
for t in issued:
    assert (t in visible.values()) != (t in hidden)
    assert verify(t); actual+=1
# Real alternate same-F/different-nonce signatures exist standardly but stay unrepresented.
alternates=sum(t[0] in visible for t in hidden)
assert alternates
# Nonce and signature are both canonical guessed bits in this finite fixture; exact repeat same choices.
def guesses(t):return t[1]+t[2]
for f,t in visible.items():assert guesses(t)==guesses(visible[f])
print('native rows',len(F),'positive',sum(truth.values()),'negative',len(visible))
print('stages',stages,'literal duplicate lookups',reused,'issued',len(issued),'stripped',len(hidden),'actual verify checks',actual)
print('valid alternate tokens on old negative formula (all private)',alternates,'retained unique tokens',len(visible))
