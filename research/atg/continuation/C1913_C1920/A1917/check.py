from pathlib import Path
import importlib.util,sys,itertools,random,os
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1917);parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def bits(i,k):return tuple((i>>(k-1-j))&1 for j in range(k))
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def preimage(perm,y):
    k=4
    return make(tuple(tuple((i,1-b) for i,b in enumerate(bits(x,k))) for x in range(16) if perm[x]!=y))
def pack(*xs):return b''.join(len(x).to_bytes(4,'big')+x for x in xs)

class Ledger:
    def __init__(self):
        self.c=Ed25519PrivateKey.generate();self.q=Ed25519PrivateKey.generate()
        self.log={};self.prom={}
    def issue(self,F,root,prior=None):
        r=os.urandom(16);s=self.c.sign(pack(bytes(F),r));t=self.q.sign(pack(b'fixture K',bytes(F),r,s))
        self.c.public_key().verify(s,pack(bytes(F),r));self.q.public_key().verify(t,pack(b'fixture K',bytes(F),r,s))
        idx=len(self.log);self.log[idx]=(F,r,s,t,root,prior)
        if prior is not None:assert prior<idx
        return idx
    def trace(self,i,w):
        F,_,_,_,root,prior=self.log[i];assert val(F,w)
        if prior is None:return root,w
        return self.trace(prior,w)  # literal tautology-strengthening witness identity

neg=positive=promotions=descents=rawcontrols=records=collisions=0
for _ in range(70):
    perm=list(range(16));rng.shuffle(perm)
    xs=rng.sample(range(16),7)
    old=[preimage(perm,perm[x]) for x in xs[:3]]
    new=[preimage(perm,perm[x]) for x in xs[3:]]
    inv={perm[x]:x for x in range(16)}
    L=Ledger()
    for i,F in enumerate(old):
        k=L.issue(F,('old',i));assert val(F,bits(xs[i],4))
    # independent new target, known only to hypothetical NEG-reduction
    Fstar=new[0];xstar=xs[3];ystar=perm[xstar]
    assert all(val(Fstar,w)==(perm[int(''.join(map(str,w)),2)]==ystar) for w in A(4));rawcontrols+=16
    assert val(Fstar,bits(xstar,4))
    # Toy fixed-root NEG projector on this fresh formula, intentionally computes
    # protected preimage via a public toy inversion table. The real theorem
    # rules this out under OWF, not by testing the toy table.
    i=rng.randrange(3)
    def toy_negative_project(w):
        assert val(Fstar,w)
        return bits(inv[perm[xs[i]]],4)
    assert val(old[i],toy_negative_project(bits(xstar,4)));neg+=1
    # Toy positive policy yields actual preimage on the same Y* distribution.
    w=bits(inv[ystar],4);assert val(Fstar,w) and perm[int(''.join(map(str,w)),2)]==ystar
    positive+=1
    # Promotion legitimately changes sink set; choose later new slot from actual
    # earlier real signature bytes, avoiding already allocated slots.
    avail=list(range(len(new)));prev=0
    for _ in range(len(new)):
        choose=L.log[prev][2][0]%len(avail);j=avail.pop(choose)
        g=new[j];base=L.issue(g,('new',j));L.prom[j]=base;promotions+=1
        # new follow-up literal with tautological marker from previous nonce:
        F=make(parse(g)+(( (0,0),(0,1) ),)*(1+L.log[base][1][0]%3))
        nxt=L.issue(F,('new',j),base)
        root,w=L.trace(nxt,bits(xs[3+j],4))
        assert root==('new',j) and val(g,w);descents+=1
        prev=nxt
    records+=len(L.log)
print(f'{neg} fixed-root NEG reduction fixtures, {positive} positive reduction fixtures, {rawcontrols} actual preimage assignment checks')
print(f'{promotions} adaptive fresh-root promotions, {descents} strictly earlier target projections, {records} genuine signed child/master records')
print('Toy permutation is invertible by known table; these checks validate reductions and role bookkeeping, not OWF hardness.')
