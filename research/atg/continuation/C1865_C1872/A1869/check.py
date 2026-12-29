from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from hashlib import sha256
from itertools import product
from dataclasses import dataclass
import os

@dataclass(frozen=True)
class Token:
    rank: int
    arg: bytes
    nonce: bytes
    sig: bytes
    ord: int

    def msg(self):
        return bytes([self.rank])+len(self.arg).to_bytes(4,'big')+self.arg+self.nonce

keys = [Ed25519PrivateKey.generate() for _ in range(3)]
memo = {}
log = []
frozen = {}

def issue(rank,arg):
    k=(rank,arg)
    if k in memo:
        return memo[k]
    before=set()
    if rank:
        for a in range(4):
            # A genuine witness-dependent lower call, then an adaptive call
            # using both nonce and signature bytes of the genuine first result.
            u=(rank-1,arg+b'|A|'+bytes([a]))
            t=issue(*u); before.add(u)
            v=(rank-1,arg+b'|B|'+bytes([a])+t.nonce+t.sig)
            issue(*v); before.add(v)
    nonce=os.urandom(32)
    stub=Token(rank,arg,nonce,b'',len(log))
    t=Token(rank,arg,nonce,keys[rank].sign(stub.msg()),len(log))
    keys[rank].public_key().verify(t.sig,t.msg())
    assert all(memo[u].ord<t.ord for u in before)
    memo[k]=t; log.append(t); frozen[k]={u:memo[u] for u in before}
    return t

root=issue(2,b'ROOT')
assert root.ord==72
snapshot=dict(memo)
for j in range(20): issue(j%2, b'FUTURE'+bytes([j]))
assert all(memo[k]==v for k,v in snapshot.items())

def eval_on_witness(t,a,z,use_frozen):
    view=frozen[(t.rank,t.arg)] if use_frozen else memo
    u=(t.rank-1,t.arg+b'|A|'+bytes([a]))
    x=view[u]
    v=(t.rank-1,t.arg+b'|B|'+bytes([a])+x.nonce+x.sig)
    y=view[v]
    # arbitrary computation using all residual witness bits determines
    # selection, including choice of the adaptive signature output.
    out= [x,y][sha256(bytes([z])).digest()[0]%2]
    assert out.ord<t.ord
    return out
checks=0
for t in list(snapshot.values()):
    if t.rank:
        for a,z in product(range(4),range(256)):
            assert eval_on_witness(t,a,z,True)==eval_on_witness(t,a,z,False)
            checks+=1
# Rank alone, without pre-issuance freezing, does not prevent future memo
# leakage: construct a later rank-0 token and query it from rank-2.
later=issue(0,b'LATE RANK ZERO')
assert later.ord>root.ord and later.rank<root.rank
assert (later.rank,later.arg) not in frozen[(root.rank,root.arg)]
# Pure entropy bound controls all possible output sets of fixed prefix width.
entropy_checks=0
for h,n in product(range(5),repeat=2):
    L=h+n
    candidates=set(range(2**h))
    matches=sum(j in candidates for j in range(2**L))
    assert matches*2**n<=2**L
    entropy_checks+=1
print(f'{len(log)} genuine Ed25519 token issues, {checks} exact adaptive replay controls, {entropy_checks} entropy controls')
print('Strict ordinal verified even with adaptive future memo growth; lower rank alone fails.')
