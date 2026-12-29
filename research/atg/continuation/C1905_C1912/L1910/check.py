from pathlib import Path
import importlib.util,sys,random,itertools
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('raw1910',p);a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1910);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
S=dict(formulas=0,parses=0,memo_sigs=0,memo_reuses=0,prior_guards=0,future_blocks=0,old_conflict_lifts=0,recursive_levels=0,reified_witnesses=0,ambient_competitors=0)
def less(F,w):
    n=len(w);sel=tuple(range(n,2*n));cs=list(a.parse(F));cs.append(tuple((s,1) for s in sel))
    for i,s in enumerate(sel):
        if not w[i]:cs.append(((s,0),));continue
        cs.append(((s,0),(i,0)));cs.extend(((s,0),(j,w[j])) for j in range(i))
    return a.encode(tuple(cs))
def parse_less(F,G):
    cs=a.parse(F);gs=a.parse(G);n=a.width(cs);off=len(cs)
    if len(gs)<=off or gs[:off]!=cs or gs[off]!=tuple((n+i,1) for i in range(n)):return None
    off+=1;w=[]
    for i in range(n):
        if off>=len(gs):return None
        s=n+i;c=gs[off];off+=1
        if c==((s,0),):w.append(0);continue
        if c!=((s,0),(i,0)):return None
        for j,b in enumerate(w):
            if off>=len(gs) or gs[off]!=((s,0),(j,b)):return None
            off+=1
        w.append(1)
    w=tuple(w)
    return w if off==len(gs) and less(F,w)==G else None
def lower(F,w,z):
    assert z<w and a.verify(F,a.mark(z));n=len(w);i=next(j for j in range(n) if z[j]!=w[j])
    zz=z+tuple(int(i==j) for j in range(n));assert a.verify(less(F,w),a.mark(zz));return zz
def msg(G):return len(G).to_bytes(8,'big')+bytes(G)
class Memo:
    def __init__(self):self.M={};self.freeze={}
    def blocked(self,G):
        for F,w in self.freeze.items():
            if w is None:continue
            if G==F:return True
            u=parse_less(F,G)
            if u is not None and w<u:return True
        return False
    def sign(self,G):
        if self.blocked(G):S['future_blocks']+=1;return None
        if G in self.M:S['memo_reuses']+=1;return self.M[G]
        sig=sk.sign(msg(G));pk.verify(sig,msg(G));self.M[G]=sig;S['memo_sigs']+=1;return sig
    def settle(self,F,w):
        if w is not None:
            assert a.verify(F,a.mark(w))
            for G in self.M:
                if G==F:return None
                u=parse_less(F,G)
                if u is not None and w<u:return None
        G=F if w is None else less(F,w)
        sig=self.sign(G)
        if sig is None:return None
        self.freeze[F]=w;S['prior_guards']+=1;return sig
for n in range(1,5):
    for _ in range(12):
        cs=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,6)))+tuple(((j,0),(j,1)) for j in range(n))
        F=a.encode(cs);raw=list(itertools.product((0,1),repeat=n));pos=[w for w in raw if a.verify(F,a.mark(w))]
        for u in raw:
            G=less(F,u);assert parse_less(F,G)==u;S['parses']+=1
        M=Memo();w=min(pos) if pos else None;assert M.settle(F,w) is not None;S['formulas']+=1
        if w is not None:
            assert M.sign(F) is None
            for u in raw:
                if w<u:
                    assert M.sign(less(F,u)) is None;lower(F,u,w);S['old_conflict_lifts']+=1
                elif u==w:assert M.sign(less(F,u))==M.M[less(F,u)]
                else:assert M.sign(less(F,u)) is not None and u not in pos
            if any(w<u for u in raw):
                other=Memo();u=next(u for u in raw if w<u);other.sign(less(F,u));assert other.settle(F,w) is None
# Finite diagnostic record reification: a deterministic unique framed record
# for a raw F per literal toy signature. Full real signature Cook is external.
def toy_sig(G):return ((len(G)+sum(G))&1,)
def makeR(F,n):
    # d=(rail, raw F-witness or zero-pad, 1-bit diagnostic signature).
    def verify(d):
        tag=d[0];w=d[1:n+1];s=d[-1:]
        return (w==(0,)*n and s==toy_sig(F)) if tag==0 else (a.verify(F,a.mark(w)) and s==toy_sig(less(F,w)))
    width=n+2
    cs=tuple(tuple((j,1-b) for j,b in enumerate(d)) for d in itertools.product((0,1),repeat=width) if not verify(d))
    G=a.encode(cs);assert a.width(a.parse(G))==width
    return G,verify
for initial in (0,1):
    F=a.encode((((0,initial),),));w=(initial,);M=Memo();assert M.settle(F,w)
    # Both levels preserve the same accepted MIN rail in the represented memo;
    # the ambient NEG rail exists but its forbidden signature is never issued.
    for depth in range(3):
        n=len(w);R,V=makeR(F,n);d=(1,)+w+toy_sig(less(F,w));neg=(0,)+(0,)*n+toy_sig(F)
        assert V(d) and a.verify(R,a.mark(d));S['reified_witnesses']+=1
        assert V(neg) and a.verify(R,a.mark(neg)) and neg<d
        assert M.sign(F) is None;lower(R,d,neg);S['ambient_competitors']+=1
        assert M.settle(R,d) is not None
        S['recursive_levels']+=1;F,w=R,d
print(S)
