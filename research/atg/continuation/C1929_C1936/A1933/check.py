from pathlib import Path
import importlib.util,sys,itertools,random
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1933);parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def bits(i,k):return tuple((i>>(k-1-j))&1 for j in range(k))
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def preimage(perm,y,k=2):
    return make(tuple(tuple((j,1-b) for j,b in enumerate(bits(x,k))) for x in range(2**k) if perm[x]!=y))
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
def selector(G,xs):
    n=len(G);ib=(n-1).bit_length();k=2;sv=tuple(range(ib+k,ib+k+n));C=[tuple((s,1) for s in sv)]
    C.extend(((s,0),(t,0)) for s,t in itertools.combinations(sv,2))
    for i,s in enumerate(sv):
        C.extend(((s,0),(j,b)) for j,b in enumerate(bits(i,ib)))
        C.extend(((s,0),)+tuple((ib+j,b) for j,b in cl) for cl in parse(G[i]))
    F=make(C)
    ws=[bits(i,ib)+bits(x,k)+tuple(int(j==i) for j in range(n)) for i,x in enumerate(xs)]
    assert [w for w in A(ib+k+n) if val(F,w)]==ws
    return F,ws
def pack(*xs):return b''.join(len(x).to_bytes(4,'big')+x for x in xs)
class Signer:
    def __init__(self):self.c=Ed25519PrivateKey.generate();self.q=Ed25519PrivateKey.generate();self.cache={}
    def issue(self,F):
        if F not in self.cache:
            r=rng.getrandbits(128).to_bytes(16,'big');s=self.c.sign(pack(bytes(F),r));t=self.q.sign(pack(b'K fixture',bytes(F),r,s))
            self.cache[F]=(r,s,t)
        r,s,t=self.cache[F];self.c.public_key().verify(s,pack(bytes(F),r));self.q.public_key().verify(t,pack(b'K fixture',bytes(F),r,s))
        return self.cache[F]

maskdiagrams=tagchecks=pivots=proj=confs=records=advice=0
for _ in range(30):
    signer=Signer();perm=list(range(4));rng.shuffle(perm);xs=list(range(4));rng.shuffle(xs)
    G=[preimage(perm,perm[x]) for x in xs]
    old=[signer.issue(g) for g in G]
    # All public literals identical across subsets, hidden signatures selected,
    # actual exposed witness vs accepted negative forces each exact tag.
    for S in A(4):
        maskdiagrams+=1
        oldneg=[old[i] for i in range(4) if not S[i]]
        oldpos=[bits(xs[i],2) for i in range(4) if S[i]]
        for i in range(4):
            if S[i]:
                w=bits(xs[i],2);assert val(G[i],w)
                H=less(G[i],w);assert not any(val(H,z) for z in A(4));signer.issue(H)
            else:
                assert old[i] in oldneg
                for w in oldpos:assert not val(G[i],w)
            tagchecks+=1
    # Independent positive-selector groups, one public formula per group.
    groups=[]
    for jj in range(2):
        order=rng.sample(range(4),3);gg=[preimage(perm,perm[x]) for x in order]
        F,ws=selector(gg,order);groups.append((gg,F,ws))
    for pp in itertools.product(range(3),repeat=2):
        for j,r in enumerate(pp):
            gg,F,ws=groups[j];w=ws[r];assert val(F,w);pivots+=1
            H=less(F,w);token=signer.issue(H)
            oldneg={i:signer.issue(gg[i]) for i in range(r)}
            # Actual every earlier selector witness projects to actual old negative slot.
            for i in range(r):
                z=ws[i];assert z<w and val(H,liftless(z,w))
                assert val(gg[i],z[2:4]);assert i in oldneg;proj+=1
            # A later candidate is incompatible because the exposed pivot lifts smaller.
            for k in range(r+1,3):
                HH=less(F,ws[k]);assert val(HH,liftless(w,ws[k]));confs+=1
    # A bounded advice enumeration can try all possible preimage codes;
    # toy width 2 illustrates actual checker.
    for y in range(4):
        F=preimage(perm,y);hits=[w for w in A(2) if val(F,w)]
        assert len(hits)==1;advice+=len(list(A(2)))
    records+=len(signer.cache)

partitions=orderparts=0
# Arbitrary adaptive transcript leaves represented by arbitrary assignments of
# S to <=2^b labels, each leaf may choose its own set of t queried indices.
for b in range(4):
 for t in range(1,5):
    for _ in range(80):
        masks=list(A(4));code={S:rng.randrange(2**b) for S in masks}
        programs={l:(rng.sample(range(4),t),tuple(rng.randrange(2) for _ in range(t))) for l in range(2**b)}
        win=0
        for S in masks:
            js,answers=programs[code[S]]
            win+=tuple(S[j] for j in js)==answers
        assert win<=2**b*2**(4-t);partitions+=1
for b in range(4):
 for t in range(1,4):
    for _ in range(80):
        rr=list(itertools.product(range(3),repeat=3));code={S:rng.randrange(2**b) for S in rr}
        pg={l:(rng.sample(range(3),t),tuple(rng.randrange(3) for _ in range(t))) for l in range(2**b)}
        win=0
        for S in rr:
            js,a=pg[code[S]];win+=tuple(S[j] for j in js)==a
        assert win<=2**b*3**(3-t);orderparts+=1
print(f'{maskdiagrams} shared-public exposure diagrams, {tagchecks} actual forced-tag checks; {pivots} positive-selector pivot queries, {proj} earlier-target lifts, {confs} wrong-later MIN conflicts')
print(f'{records} actual signed child/master pairs, {partitions} binary and {orderparts} ternary transcript counting controls, {advice} toy advice enumeration steps')
print('Toy supports and permutation inverse check structure, not cryptographic security or full bounded-arithmetic model formalization.')
