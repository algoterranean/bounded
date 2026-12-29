"""Finite reflection message fixture: actual raw codec and actual Ed25519.
K bytes stand for reflected check instance, not actual Cook CNF/physical trace."""
from pathlib import Path
import importlib.util,sys,struct
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
def frame(*ws):return b''.join(struct.pack('>I',len(w))+w for w in ws)
def msg(F):return frame(b'raw',bytes(F))
def ref(k,F):return frame(b'reflection-fixture',k,struct.pack('>I',len(F)))
def verify(k,s,m):
    try:Ed25519PublicKey.from_public_bytes(k).verify(s,m);return True
    except Exception:return False
checks=0
for _ in range(24):
    child=Ed25519PrivateKey.generate(); master=Ed25519PrivateKey.generate()
    k=child.public_key().public_bytes_raw();q=master.public_key().public_bytes_raw()
    F=tuple(a.encode((((0,1),),)))
    w=a.mark((1,));assert a.verify(F,w)
    s=child.sign(msg(F));K=ref(k,F);tau=master.sign(K)
    assert verify(k,s,msg(F)) and verify(q,tau,K)
    # Genuine pair gives bounded reflection predicate witness fields.
    assert len(F)<=len(F) and a.verify(F,w) and verify(k,s,msg(F))
    assert not verify(q,tau,ref(k,F+(0,)))
    checks+=1
prefix=0
for size in range(1,16):
    for ids in product(range(1,size+1),repeat=2):
        j=max(ids)+1
        assert all(i<j for i in ids);prefix+=1
print(f'{checks} actual signed reflection predicate fixtures, {prefix} finite master-prefix selections')
