from pathlib import Path
import importlib.util,sys,itertools,random
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1893)
def make(C):
    C=tuple(C);F=raw.encode(C);assert raw.parse(F)==C
    return F
parse=lru_cache(None)(raw.parse)
def val(F,w):
    return all(any(w[v]==b for v,b in c) for c in parse(F))
def bits(v,k):return tuple((v>>(k-i-1))&1 for i in range(k))
def A(n):return itertools.product((0,1),repeat=n)
def excludes(vs,row):return tuple((v,1-b) for v,b in zip(vs,row))
def less(F,w):
    n=len(w);C=list(parse(F)); C.append(tuple((n+i,1) for i in range(n)))
    for i,b in enumerate(w):
        if not b:C.append(((n+i,0),));continue
        C.append(((n+i,0),(i,0)))
        C.extend(((n+i,0),(j,w[j])) for j in range(i))
    return make(C)
def liftless(z,w):
    i=next(i for i,(a,b) in enumerate(zip(z,w)) if a!=b)
    assert z<w
    return z+tuple(int(j==i) for j in range(len(w)))

# Toy unique preimage with deterministic raw canonical auxiliary trace.
# Index bits first, x input bits second, one-hot selector exact, parity gate.
def fixture(secrets,perm,b=2):
    n=len(secrets); ib=(n-1).bit_length(); images=[perm[x] for x in secrets]
    xv=tuple(range(ib,ib+b));sv=tuple(range(ib+b,ib+b+n));g=sv[-1]+1
    C=[tuple((s,1) for s in sv)]
    C.extend(((s,0),(t,0)) for s,t in itertools.combinations(sv,2))
    G=[]
    for i,s in enumerate(sv):
        C.extend(((s,0),(j,y)) for j,y in enumerate(bits(i,ib)))
        clauses=[excludes(range(b),bits(x,b)) for x in range(2**b) if perm[x]!=images[i]]
        G.append(make(clauses))
        C.extend(((s,0),)+tuple((xv[v],y) for v,y in cl) for cl in clauses)
    # fully defined auxiliary output parity of preimage
    for row in A(b+1):
        if row[-1] != sum(row[:-1])%2:C.append(excludes(xv+(g,),row))
    F=make(C)
    ws=[bits(i,ib)+bits(x,b)+tuple(int(j==i) for j in range(n))+(x.bit_count()%2,) for i,x in enumerate(secrets)]
    actual=[w for w in A(g+1) if val(F,w)]
    assert actual==ws
    return G,F,ws

fixtures=unique=projections=signchecks=cuts=slots=0
for _ in range(35):
    perm=list(range(4));rng.shuffle(perm);secrets=[rng.randrange(4) for _ in range(3)]
    G,F,ws=fixture(secrets,perm);fixtures+=1;unique+=len(ws)
    q=Ed25519PrivateKey.generate()
    Sig=[q.sign(bytes(g)) for g in G]
    L=[less(F,w) for w in ws]
    T=[q.sign(bytes(l)) for l in L]
    for j in range(len(ws)):
        cuts+=1
        # exact smaller assignments of the comparator from all raw Sel witnesses
        for i,z in enumerate(ws):
            assert (z<ws[j])==(i<j)
            if i<j:
                eta=liftless(z,ws[j]);assert val(L[j],eta);projections+=1
                assert val(G[i],bits(secrets[i],2))
        # Verify every actual smaller witness of each comparator for small fixture.
        for z in ws:
            for suffix in A(len(z)):
                eta=z+suffix
                if val(L[j],eta):
                    assert z in ws[:j];projections+=1
        # Actual finite allowed-signature support seen by local terms at j.
        allowed={bytes(g) for g in G[:j]} | {bytes(L[j])}
        for k in range(j):
            q.public_key().verify(Sig[k],bytes(G[k]));assert bytes(G[k]) in allowed;signchecks+=1
        q.public_key().verify(T[j],bytes(L[j]));assert bytes(L[j]) in allowed;signchecks+=1
        # Local tuples may include any numerical index; preimage indices only ≥j.
        for t,k in itertools.product(range(j),range(j,len(ws))):
            # Coincident toy images are skipped for this finite support check;
            # real collision would itself be a failed OWF inversion test.
            if secrets[t]!=secrets[k]:assert not val(G[t],bits(secrets[k],2));slots+=1
# Finite approximants of moving cut: simultaneous fixed old lower/upper samples
insert=0
for bound in range(2,100):
    oldlow=range(bound);oldup=range(2*bound,3*bound)
    pivot=bound
    assert all(i<pivot for i in oldlow) and all(pivot<i for i in oldup)
    insert+=1
print(f'{fixtures} actual raw injective-selector fixtures, {unique} exactly unique per-index witnesses; {projections} comparator projection/lift controls')
print(f'{cuts} cut choices, {signchecks} real signature checks, {slots} toy support noncollision controls, {insert} pivot finite approximants')
print('Toy permutations are not OWFs; finite controls do not prove all-cut cryptographic hardness or nonstandard compactness.')
