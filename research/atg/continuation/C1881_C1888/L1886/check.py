"""Finite actual raw selector and strict-comparator tests. Cryptographic
hardness/ultrapower claim is the separate proof, not a finite simulation."""
from pathlib import Path
import importlib.util,sys,random,itertools
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
s=importlib.util.spec_from_file_location('raw1886',p);a=importlib.util.module_from_spec(s);sys.modules[s.name]=a;s.loader.exec_module(a)
rng=random.Random(1886);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
S=dict(fixtures=0,preimage_lifts=0,raw_projections=0,selector_rejects=0,comparators=0,comparator_lifts=0,protected_projections=0,signature_checks=0,finite_cut_minima=0)
def bits(j,w):return tuple((j>>q)&1 for q in range(w-1,-1,-1))
def num(b):return sum(z<<(len(b)-1-i) for i,z in enumerate(b))
def sign(F):
    msg=len(F).to_bytes(8,'big')+bytes(F)+rng.randbytes(24);sig=sk.sign(msg);pk.verify(sig,msg);S['signature_checks']+=1
def strictly_less(F,w):
    n=len(w);sels=tuple(range(n,2*n));cs=list(a.parse(F));cs.append(tuple((s,1) for s in sels))
    for i,s in enumerate(sels):
        if not w[i]:cs.append(((s,0),));continue
        cs.append(((s,0),(i,0)))
        cs.extend(((s,0),(j,w[j])) for j in range(i))
    G=a.encode(tuple(cs));assert a.width(a.parse(G))==2*n
    def lift(z):
        assert z<w;i=next(j for j in range(n) if z[j]!=w[j])
        out=z+tuple(int(j==i) for j in range(n));assert a.verify(G,a.mark(out));return out
    return G,lift
def trial(n,bw):
    perm=list(range(1<<bw));rng.shuffle(perm)
    X=[rng.randrange(1<<bw) for _ in range(n)];Y=[perm[x] for x in X]
    Gcs=[]
    for y in Y:
        Gcs.append(tuple(tuple((j,1-b) for j,b in enumerate(bits(x,bw))) for x in range(1<<bw) if perm[x]!=y))
    G=[a.encode(c) for c in Gcs]
    for i in range(n):assert a.verify(G[i],a.mark(bits(X[i],bw)))
    iw=(n-1).bit_length()
    def build(fallback=None):
        # lex order index, then real-branch flag, then preimage bits, then one-hot selectors.
        f=iw;x0=iw+1;s0=x0+bw;N=s0+n;cs=[]
        if fallback is None:cs.append(((f,1),))
        else:
            cs.extend(((f,1),(j,b)) for j,b in enumerate(bits(fallback,iw)))
            cs.extend(((f,1),(j,0)) for j in range(x0,N))
        cs.append(((f,0),)+tuple((s0+i,1) for i in range(n)))
        for i,j in itertools.combinations(range(n),2):cs.append(((s0+i,0),(s0+j,0)))
        for i in range(n):
            ss=s0+i
            cs.extend(((ss,0),(j,b)) for j,b in enumerate(bits(i,iw)))
            cs.extend(((ss,0),)+tuple((x0+j,b) for j,b in c) for c in Gcs[i])
        F=a.encode(tuple(cs));assert a.width(a.parse(F))==N
        def lift(i,x):
            w=bits(i,iw)+(1,)+bits(x,bw)+tuple(int(j==i) for j in range(n));assert a.verify(G[i],a.mark(bits(x,bw))) and a.verify(F,a.mark(w));S['preimage_lifts']+=1;return w
        def project(w):
            assert a.verify(F,a.mark(w));i=num(w[:iw])
            if not w[f]:
                assert fallback is not None and i==fallback and all(b==0 for b in w[x0:]);return None
            assert i<n and a.verify(G[i],a.mark(w[x0:s0]));S['raw_projections']+=1;return i
        rows=[lift(i,X[i]) for i in range(n)]
        for w in rows:assert project(w)==num(w[:iw])
        for i,x in itertools.product(range(n),range(1<<bw)):
            if x==X[i]:continue
            w=bits(i,iw)+(1,)+bits(x,bw)+tuple(int(j==i) for j in range(n));assert not a.verify(F,a.mark(w));S['selector_rejects']+=1
        return F,rows,project,N,iw
    F,W,project,N,iw=build();S['fixtures']+=1
    # All finite suffix cuts have a minimum at their transition. The nonstandard
    # model has no such represented transition; tests only validate comparator.
    for c in range(1,n):
        assert W[c]==min(W[c:]);S['finite_cut_minima']+=1
        C,lift=strictly_less(F,W[c]);S['comparators']+=1
        for w in W:
            smaller=w<W[c];assert smaller==(project(w)<c)
            if smaller:
                z=lift(w);assert project(z[:N])<c;S['comparator_lifts']+=1
        # Sign actual comparator as a record; in finite suffix simulation its
        # smaller witnesses are excluded from the selected witness family.
        sign(C)
    # Same public list, fixed literal fallback at a protected standard index r.
    r=rng.randrange(1,n)
    F2,W2,project2,N2,iw=build(r)
    w=bits(r,iw)+(0,)+(0,)*(N2-iw-1)
    assert a.verify(F2,a.mark(w)) and project2(w) is None
    C,lift=strictly_less(F2,w);S['comparators']+=1;sign(C)
    for v in W2:
        if v<w:
            z=lift(v);j=project2(z[:N2]);assert j<r
            sign(G[j]);S['protected_projections']+=1
        else:assert project2(v)>=r
    assert len([v for v in W2 if v<w])==r
for _ in range(20):trial(rng.randrange(3,8),rng.randrange(2,4))
print(S)
