"""Actual 3-round cross-token leakage/preemption fixture (not crypto security test)."""
from pathlib import Path
import importlib.util,sys,hashlib
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
P=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
s=importlib.util.spec_from_file_location("d1801pinned",P)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
m=(16384,1024,64);L=tuple(8*x for x in m)
F=tuple(A.encode((((x-1,0),(x-1,1)),)) for x in m)
key=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=key.public_key()
def msg(i,r):return len(F[i]).to_bytes(8,"big")+bytes(F[i])+len(r).to_bytes(8,"big")+bytes(r)
def issue(i):
    r=tuple(v&1 for v in hashlib.shake_256(bytes((i,))).digest(L[i]))
    s=key.sign(msg(i,r));pk.verify(s,msg(i,r));return (i,r,s)
def sbits(s):return tuple((b>>i)&1 for b in s for i in reversed(range(8)))
def sbytes(a):return bytes(sum(a[j+i]<<(7-i) for i in range(8)) for j in range(0,len(a),8))
def carries(i,token):
    _,r,s=token;data=r+sbits(s);assert len(data)<=m[i]
    w=A.mark(data+(0,)*(m[i]-len(data)));assert A.verify(F[i],w);return w
def decode(i,w):
    d=A.unmark(w);r=d[:L[i]];s=sbytes(d[L[i]:L[i]+512])
    try:pk.verify(s,msg(i,r));return (i,r,s)
    except Exception:return None
def unsafe(tok,w):
    i,r,s=tok;pk.verify(s,msg(i,r));assert A.verify(F[i],w)
    return (tok,w)
S1=issue(0);S2=issue(1)
# initial all-signed branch -> unsafe S1, w1 embeds S2
_,w1=unsafe(S1,carries(0,S2));assert decode(1,w1)==S2
# hypothetical positive-first branch signs a smaller second query S3
S3=issue(2)
# B -> old S2, w2 embeds S3
_,w2=unsafe(decode(1,w1),carries(1,S3));assert decode(2,w2)==S3
# A replay -> S3, w3 canonical
_,w3=unsafe(decode(2,w2),A.mark((0,)*m[2]))
# B replay with w3 -> S2, choose fresh w2* not carrying S3
_,w2star=unsafe(decode(1,w1),A.mark((0,)*m[1]))
assert decode(2,w2star) is None
# A final replay uses original accepted S1 and new genuine positive w2*.
pk.verify(S1[2],msg(0,S1[1]));assert A.verify(F[1],w2star)
# Count the cross-size inequalities in the actual fixture.
assert L[1]<2*(m[0]+1) and L[2]<2*(m[1]+1)
assert m[0]+m[2]+2<L[0]//2
print(dict(actual_signature_issues=3,actual_unsafe_claims=4,raw_lengths=tuple(map(len,F)),nonce_widths=L,
           witness_widths=m,cross_recoveries=2,preemption_replay_clean=True,crypto_security_test=False))
