from pathlib import Path
import importlib.util,sys,itertools,random,os
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1949);parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def solve(F):return next((w for w in A(raw.width(parse(F))) if val(F,w)),None)
def pack(*xs):return b''.join(len(x).to_bytes(4,'big')+x for x in xs)
class Memo:
    def __init__(self):
        self.child=Ed25519PrivateKey.generate();self.master=Ed25519PrivateKey.generate();self.memo={};self.orig={}
    def issue(self,F,width,guard=0):
        if F in self.memo:return self.memo[F]
        if width<guard:raise ValueError('unreserved short')
        r=os.urandom(width);s=self.child.sign(pack(bytes(F),r));t=self.master.sign(pack(b'K fixture',bytes(F),r,s))
        self.memo[F]=(r,s,t);self.orig[F]=len(self.orig);return self.memo[F]
    def verify(self,F,t):
        r,s,m=t;self.child.public_key().verify(s,pack(bytes(F),r));self.master.public_key().verify(m,pack(b'K fixture',bytes(F),r,s))
# Exhaustively enumerate actual short *clause grammar subset*, not all bitstrings.
clauses=[(),((0,0),),((0,1),),((1,0),),((1,1),),((0,0),(1,1)),((0,1),(0,0))]
Fs=set()
for m in range(4):
    for cs in itertools.product(clauses,repeat=m):Fs.add(make(cs))
P={};L=Memo();neg=pos=checks=hits=reject=direct=0
for F in sorted(Fs):
    w=solve(F)
    if w is None:
        t=L.issue(F,8);L.verify(F,t);P[F]=(False,t);neg+=1
    else:assert val(F,w);P[F]=(True,w);pos+=1
    for z in A(raw.width(parse(F))):
        if w is None:assert not val(F,z)
        checks+=1
for guard in [32,64,128,256]:
    for F,(positive,d) in P.items():
        if not positive:
            assert L.issue(F,8,guard)==d;L.verify(F,d);hits+=1
        else:
            assert F not in L.memo and val(F,d)
    # actual novel raw literal outside initial short grammar subset
    fresh=make((((0,0),),((0,1),))+(((0,1),(0,0)),)*(guard//4))
    assert fresh not in P
    try:L.issue(fresh,8,guard)
    except ValueError:reject+=1
    else:raise AssertionError('unreserved short issue')
# Direct small variable branch: genuine checked exhaustive scan, no signing.
for _ in range(40):
    C=[((i,0),(i,1)) for i in range(3)]
    C += [tuple((rng.randrange(3),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,8))]
    F=make(C);d=raw.width(parse(F));assert d<=len(F).bit_length()
    w=solve(F)
    if w is None:assert all(not val(F,z) for z in A(d))
    else:assert val(F,w)
    direct+=1
# Distinct ordered literal contradictions despite the same tiny semantic core.
T0=((0,0),(0,1));T1=((1,0),(1,1));base=(((0,0),),((0,1),))
distinct=0;maxlen=0
for r in range(1,8):
    family={make(base+tuple(T1 if b else T0 for b in bs)) for bs in A(r)}
    assert len(family)==2**r
    for F in family:
        assert solve(F) is None
        maxlen=max(maxlen,len(F))
    distinct+=len(family)
print(f'{len(P)} actual short grammar reservations, {neg} genuine signature negatives, {pos} genuine positive witnesses, {checks} assignment checks')
print(f'{hits} immutable short memo hits under raised guards, {reject} novel-short rejects, {direct} direct small-variable scans')
print(f'{distinct} pairwise distinct within-width ordered contradictory encodings, largest fixture raw width {maxlen}')
print('Finite grammar subset and genuine signatures check source bookkeeping only, not full production K physical history or cryptographic hardness.')
