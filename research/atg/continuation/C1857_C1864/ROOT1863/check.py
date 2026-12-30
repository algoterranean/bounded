from pathlib import Path
import importlib.util,sys
from random import Random
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
rng=Random(1863)
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('z1863raw',p);P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)

def bits(v,b):return tuple((v>>i)&1 for i in range(b))
def preimage_cnf(out,perm,b):
    # Toy explicit small fixed permutation circuit truth table, exact actual CNF forbids every wrong preimage.
    return P.encode(tuple(tuple((j,1-z) for j,z in enumerate(bits(a,b))) for a in range(1<<b) if perm[a]!=out))
def msg(F):return b'actual-raw-1863'+len(F).to_bytes(8,'big')+bytes(F)

def good(pk,F,s):
    try:pk.verify(s,msg(F));return True
    except InvalidSignature:return False

controls=signs=wrong=tuples=0
for trial in range(30):
    b=4;perm=list(range(1<<b));rng.shuffle(perm)
    src=list(range(1<<b));rng.shuffle(src); n=len(src)
    G=[preimage_cnf(perm[x],perm,b) for x in src]
    sk=Ed25519PrivateKey.generate();pk=sk.public_key();sig=[sk.sign(msg(F)) for F in G]
    for i in range(n):
        for j in range(n):
            result=P.verify(G[i],P.mark(bits(src[j],b)))
            assert result==(i==j); controls+=1
            assert good(pk,G[i],sig[j])==(i==j);signs+=1
        for j,k in product((u for u in range(n) if u!=i),repeat=2):
            # Fixed finite tuple terms: copy either preimage. Enumerate arbitrary index choices.
            assert not P.verify(G[i],P.mark(bits(src[j],b)))
            assert not P.verify(G[i],P.mark(bits(src[k],b)))
            tuples+=1
        assert not good(pk,G[i],bytes(64));wrong+=1
print('actual marked preimage controls:',controls,'actual signature controls:',signs,'toy finite arbitrary-index tuple tests:',tuples,'invalid signature controls:',wrong)
# Every represented finite bit vector with opposite endpoints must have a genuine adjacent transition.
count=0
for N in range(2,15):
    for mid in product((0,1),repeat=N-2):
        v=(0,)+mid+(1,);i=next(i for i in range(N-1) if v[i]!=v[i+1]);assert i<N-1 and v[i]!=v[i+1];count+=1
print('actual finite opposite-endpoint transition controls:',count)
# Standard finite approximants: transitions drift past any given fixed small index.
checks=0
for cap in range(1,80):
    n=4*cap+2;visible=[i for i in range(n) if i>=cap];v=[int(i>=cap) for i in range(n)]
    assert v[0]==0 and v[-1]==1 and sum(v[i]!=v[i+1] for i in range(n-1))==1
    for i in range(cap-1):assert v[i]==v[i+1];checks+=1
    assert cap-1==next(i for i in range(n-1) if v[i]!=v[i+1])
print('drifting finite cut fixed-small-index adjacency controls:',checks)
