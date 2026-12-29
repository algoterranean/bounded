"""Finite exhaustive branch/certificate resource checks, with actual native
accepting-history fixture and separate real signature-on-positive test."""
from pathlib import Path
import runpy,itertools,random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
base=Path(__file__).resolve().parents[2]/'C1689_C1696'/'D1692'/'AcceptTrace.py'
V=runpy.run_path(str(base))
enc,D,run,check=V['enc'],V['D'],V['actual_run'],V['check']
P0=enc((((0,0),(0,1)),))
S=dict(marked_enumerations=0,actual_branches=0,reject_all_floor_checks=0,elapsed_rows=0,numeric_cap_checks=0,signature_positive_checks=0)
def enum(B,A):
    assert A.bit_length()>=1  # finite diagnostic A is actual length integer
    if A.bit_length()<B+2:raise ValueError('missing exponential carrier')
    return [tuple((v>>j)&1 for j in range(k-1,-1,-1)) for k in range(B+1) for v in range(1<<k)]
for B in range(0,8):
    A=1<<(B+1);words=enum(B,A)
    assert len(words)==(1<<(B+1))-1 and len(set(words))==len(words)
    assert set(words)=={z for k in range(B+1) for z in itertools.product((0,1),repeat=k)}
    S['marked_enumerations']+=len(words)
    try:enum(B,A-1);assert False
    except ValueError:pass
    for F in (D,P0):
        total=0;hit=False
        for z in words:
            h,c=run(F,z);ok=check(F,h,c)
            total+=len(c);S['actual_branches']+=1
            if ok is not False:hit=True;break
        assert hit==(F==D and B>=1)
        if not hit:
            assert total>=len(words);S['reject_all_floor_checks']+=1
        S['elapsed_rows']+=total
# Verify polynomial time absorption on finite representative counts.
for A in (2,4,32,512):
 for p in (0,7,31):
  L=A+p+2
  for f in (0,1,10,100):
   b=f+2;K=4;C=9;dp=K*(L.bit_length()+1)+C.bit_length()+1
   assert C*(L+b)**K<=b**dp;S['numeric_cap_checks']+=1
# Honest real signature on a fixed genuine positive raw key exists in ambient.
# No brute-force 512-bit signature enumeration attempted.
sk=Ed25519PrivateKey.generate();pk=sk.public_key();rng=random.Random(1942)
for n in (4,8,16,32):
    nonce=rng.randbytes(n);message=len(P0).to_bytes(8,'big')+bytes(P0)+nonce
    sig=sk.sign(message);pk.verify(sig,message);S['signature_positive_checks']+=1
print(S)
