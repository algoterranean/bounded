from pathlib import Path
import importlib.util,sys,itertools,random
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1957);parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def bits(i,k):return tuple((i>>(k-1-j))&1 for j in range(k))
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def root(perm,x):
    return make(tuple(tuple((j,1-b) for j,b in enumerate(bits(a,2))) for a in range(4) if perm[a]!=perm[x]))
def simplify(F,s):
    C=[]
    for c in parse(F):
        if (s,1) in c:continue
        C.append(tuple(l for l in c if l!=(s,0)))
    return [set(c) for c in C]
def checkBranch(F,s,G,slot):
    src=simplify(F,s)
    return all(any(c<=set((slot[i],b) for i,b in target) for c in src) for target in parse(G))
def checkCover(F,selectors,roots,entries,sealed):
    if tuple((s,1) for s in selectors) not in parse(F):return False
    return all(t in sealed and checkBranch(F,s,roots[t],slot)
               for s,(t,slot) in zip(selectors,entries)) and len(selectors)==len(entries)
def selector(roots,xs):
    sv=(4,5,6);C=[tuple((s,1) for s in sv)]
    C.extend(((a,0),(b,0)) for a,b in itertools.combinations(sv,2))
    for i,s in enumerate(sv):
        C.extend(((s,0),(j,b)) for j,b in enumerate(bits(i,2)))
        C.extend(((s,0),)+tuple((j+2,b) for j,b in c) for c in parse(roots[i]))
    F=make(C);ws=[bits(i,2)+bits(x,2)+tuple(int(j==i) for j in range(3)) for i,x in enumerate(xs)]
    assert [w for w in A(7) if val(F,w)]==ws
    return F,ws
def less(F,w):
    n=len(w);C=list(parse(F));C.append(tuple((n+i,1) for i in range(n)))
    for i,b in enumerate(w):
        if b==0:C.append(((n+i,0),));continue
        C.append(((n+i,0),(i,0)))
        C.extend(((n+i,0),(j,w[j])) for j in range(i))
    return make(C)
def liftless(z,w):
    i=next(i for i,(a,b) in enumerate(zip(z,w)) if a!=b);assert z<w
    return z+tuple(int(j==i) for j in range(len(w)))
fixtures=direct=proj=bad=comp=coverchecks=0
for _ in range(50):
    perm=list(range(4));rng.shuffle(perm);xs=rng.sample(range(4),3)
    G=[root(perm,x) for x in xs];sealed={0,1}
    sels=(0,1);entries=[(0,(2,3)),(1,(4,5))]
    C=[((0,1),(1,1))]
    for s,(t,slot) in zip(sels,entries):
        C.extend(((s,0),)+tuple((slot[i],b) for i,b in c) for c in parse(G[t]))
    C.append(((2,0),(2,1)));F=make(C);fixtures+=1
    assert checkCover(F,sels,G,entries,sealed);direct+=1
    assert not checkCover(F,sels,G,[(2,(2,3)),entries[1]],sealed);bad+=1
    missing=make(C[1:]);assert not checkCover(missing,sels,G,entries,sealed);bad+=1
    for w in A(6):
        if val(F,w):
            s=next(s for s in sels if w[s]);t,slot=entries[s]
            assert t in sealed and val(G[t],tuple(w[i] for i in slot));proj+=1
        coverchecks+=1
    S,ws=selector(G,xs);w=ws[2];H=less(S,w);assert val(S,w)
    for z in ws:
        if z<w:
            eta=liftless(z,w);assert val(H,eta)
            i=int(''.join(map(str,z[:2])),2);assert i in sealed and val(G[i],z[2:4]);comp+=1
# Independent uniform nonce support demonstration, genuine signature fixture.
key=Ed25519PrivateKey.generate();B=3;L=8;match=0;proofsupport={};signed=0
for r in range(2**L):
    nonce=bytes([r]);msg=b'fixture literal'+nonce;sig=key.sign(msg)
    key.public_key().verify(sig,msg);signed+=1
    # short compressed accessible data = 3 bits (honest toy compression)
    proof=r%(2**B)
    # arbitrary fixed proof-only extractor candidates, one nonce per proof.
    guess=proof
    proofsupport[proof]=guess
    if guess==r:match+=1
assert len(set(proofsupport.values()))<=2**B and match<=2**B
print(f'{fixtures} raw branch-cover fixtures, {direct} verified direct receipts without signatures, {coverchecks} assignments, {proj} actual sealed projections, {bad} invalid receipts rejected')
print(f'{comp} actual strict-selector comparator witness transports; {signed} real long-message signatures, {len(proofsupport)} proof-only output candidates, {match} exact nonce matches of {2**L}')
print('Toy exhaustive fixtures and signature support counting, not OWF hardness or full native verifier history.')
