"""Actual marked-CNF demand reification on finite diagnostic record checker.
Ed25519 signing is separate from the toy checker: no real cryptographic SAT
compiler or hardness claimed by the finite tests."""
from pathlib import Path
import importlib.util,sys,random,itertools,hashlib
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('raw1902',p);a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1902);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
S=dict(fixtures=0,actual_reifications=0,checked_records=0,demand_lifts=0,negative_rail_lifts=0,minimum_rail_lifts=0,protected_rejects=0,signature_checks=0,indirect_lifts=0)
def less(F,w):
    n=len(w);sel=tuple(range(n,2*n));cs=list(a.parse(F));cs.append(tuple((s,1) for s in sel))
    for i,s in enumerate(sel):
        if not w[i]:cs.append(((s,0),));continue
        cs.append(((s,0),(i,0)));cs.extend(((s,0),(j,w[j])) for j in range(i))
    return a.encode(tuple(cs))
def toy_sig(q,F):
    return tuple((hashlib.sha256(bytes([q])+bytes(F)).digest()[0]>>j)&1 for j in range(3))
def reify(check,width):
    # Exact bounded record truth-table CNF (small diagnostic analogue of
    # ordinary actual Cook encoding for the fixed record checker).
    cs=tuple(tuple((j,1-b) for j,b in enumerate(d)) for d in itertools.product((0,1),repeat=width) if not check(d))
    G=a.encode(cs);assert a.width(a.parse(G))==width
    return G
def sign(G):
    msg=len(G).to_bytes(8,'big')+bytes(G);sig=sk.sign(msg);pk.verify(sig,msg);S['signature_checks']+=1;return sig
# Distinct raw F0 contradiction and exact reification of a genuinely valid
# capped diagnostic negative record on F0. The omitted diagnostic record
# cannot appear without producing a G witness; sign G separately as a raw literal.
for n in range(1,4):
    for trial in range(6):
        if trial%3==0:cs=((),)+tuple(((j,0),(j,1)) for j in range(n))
        else:cs=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,5)))+tuple(((j,0),(j,1)) for j in range(n))
        F=a.encode(cs);q=rng.randrange(256);W=1+n+3
        def demand(d):
            tag=d[0];w=d[1:1+n];sig=d[-3:]
            if tag==0:return w==(0,)*n and sig==toy_sig(q,F)
            return a.verify(F,a.mark(w)) and sig==toy_sig(q,less(F,w))
        G=reify(demand,W);assert G!=F
        sign(G);S['fixtures']+=1;S['actual_reifications']+=1
        # Reification witness is the actual framed diagnostic record.
        for d in itertools.product((0,1),repeat=W):
            accepted=demand(d);assert a.verify(G,a.mark(d))==accepted;S['checked_records']+=1
            if not accepted:continue
            S['demand_lifts']+=1
            if d[0]==0:S['negative_rail_lifts']+=1
            else:S['minimum_rail_lifts']+=1
            # Adding any fitting demanded record to the protected finite
            # witness family creates an immediate actual G witness.
            assert a.verify(G,a.mark(d));S['protected_rejects']+=1
            # A raw unrelated guarded copy with fixed marker has actual
            # transport from every demand; literal renaming doesn't help.
            H=a.encode(a.parse(G)+(((W,1),),));assert H!=G and a.verify(H,a.mark(d+(1,)));S['indirect_lifts']+=1
        neg=lambda r:r==toy_sig(q,F)
        N=reify(neg,3);sign(N);S['actual_reifications']+=1
        assert a.verify(N,a.mark(toy_sig(q,F)))
        if trial%3==0:
            assert all(not a.verify(F,a.mark(w)) for w in itertools.product((0,1),repeat=n))
print(S)
