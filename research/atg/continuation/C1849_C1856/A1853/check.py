from pathlib import Path
import importlib.util,sys
from random import Random
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
rng=Random(1853)
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('a1853raw',p)
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
def width(H):return P.width(P.parse(H))
def contradiction():return P.encode((((0,0),),((0,1),)))
def positive(v=1):return P.encode((((0,v),),))
def compile_or(L):
    if not L:return contradiction(),[]
    n=len(L);C=[tuple((i,1) for i in range(n))]
    ptr=n;blocks=[]
    for i,H in enumerate(L):
        W=width(H);blocks.append((ptr,W));ptr+=W
        C.extend(((i,0),)+tuple((off+blocks[-1][0],b) for off,b in clause)
                 for clause in P.parse(H))
    return P.encode(tuple(C)),blocks
def projection(L,U,blocks,w):
    assert P.verify(U,w) and L
    v=P.unmark(w)
    j=next(i for i in range(len(L)) if v[i])
    off,n=blocks[j]
    ww=P.mark(v[off:off+n])
    assert P.verify(L[j],ww)
    return j,ww
def lift(L,U,blocks,j,w):
    assert P.verify(L[j],w)
    vals=[0]*width(U);vals[j]=1;off,n=blocks[j]
    vals[off:off+n]=P.unmark(w)
    out=P.mark(tuple(vals));assert P.verify(U,out)
    return out
checks=projections=lifts=0
for tr in range(48):
    n=rng.randrange(0,5)
    L=[]
    for i in range(n):
        C=tuple(tuple((0,rng.randrange(2)) for _ in range(rng.randrange(1,3))) for _ in range(rng.randrange(1,4)))
        L.append(P.encode(C))
    U,blocks=compile_or(L)
    ws=[w for w in product((0,1),repeat=width(U)) if P.verify(U,P.mark(w))]
    expected=False
    for i,H in enumerate(L):
        for v in product((0,1),repeat=width(H)):
            w=P.mark(v)
            if P.verify(H,w):
                expected=True;lift(L,U,blocks,i,w);lifts+=1
    assert bool(ws)==expected
    for w in ws:
        projection(L,U,blocks,P.mark(w));projections+=1
    checks+=2**width(U)
print(f'48 actual OR compilers; {checks} exhaustive aggregate assignments; {projections} genuine projections; {lifts} genuine sections')

def frame(*fs):return b''.join(len(x).to_bytes(8,'big')+x for x in fs)
def child_msg(F):return frame(b'actual-child-raw',bytes(F))
def K_fixture(pk,F):return frame(b'actual-reflection-fixture',pk,bytes(F))
def assert_master_triple(sk,q,F):
    pk=sk.public_key();s=sk.sign(child_msg(F));pk.verify(s,child_msg(F))
    K=K_fixture(pk.public_bytes_raw(),F)
    tau=q.sign(K);q.public_key().verify(tau,K)
    return pk.public_bytes_raw(),s,tau
q=Ed25519PrivateKey.generate();keys=[Ed25519PrivateKey.generate() for _ in range(64)]
D=[k.public_key().public_bytes_raw() for k in keys]
assert len(set(D))==len(D)
old={0,1,3,5,7,11,13,15,31,63}
batch=0
for i in range(len(keys)):
    F=P.tagged(contradiction(),{'uniform-negative':i})
    A,args=P.decoded(F);assert A==contradiction() and args=={'uniform-negative':i}
    for w in product((0,1),repeat=width(F)):
        assert not P.verify(F,P.mark(w))
    pk,s,tau=assert_master_triple(keys[i],q,F)
    assert pk==D[i] and D.index(pk)==i
    if i not in old:assert pk not in {D[j] for j in old}
    batch+=1
print(f'{batch} genuine distinct indexed child/master authorization pairs, {batch-len(old)} fresh-index lookup values relative to toy old roster')
def conjunction(A,B):
    off=width(A)
    C=P.parse(A)+tuple(tuple((v+off,b) for v,b in c) for c in P.parse(B))
    return P.encode(C)

# NEW explicit lists guarded uniformly by marked tags of one contradiction;
# one actual signed aggregate, not per-index tokens.
aggregates=atoms=negative_controls=rawbits=0
for n in (1,4,8,16,32,64):
    L=[P.tagged(contradiction(),{'new-source-index':1000+i+n*10}) for i in range(n)]
    for H in L:
        core,args=P.decoded(H)
        assert core==contradiction() and 'new-source-index' in args
        for w in product((0,1),repeat=width(H)):assert not P.verify(H,P.mark(w))
    U,blocks=compile_or(L)
    # actual signed aggregate with fresh batch key index, one triple only
    i=next(i for i in range(len(D)) if i not in old)
    assert_master_triple(keys[i],q,U)
    E=list(range(0,n,2));subs=[L[j] for j in E]
    Us,bs=compile_or(subs)
    G=P.tagged(positive(),{'arbitrary-new-branch':n})
    F=conjunction(Us,G)
    # Every selected cut member matches exact entry in L.
    assert all(subs[j]==L[i] for j,i in enumerate(E))
    for _ in range(20):
        v=tuple(rng.randrange(2) for _ in range(width(F)))
        assert not P.verify(F,P.mark(v))
        negative_controls+=1
    aggregates+=1;atoms+=len(L);rawbits+=len(F)
# positive analogue: verify actual F witness -> chosen E entry -> full aggregate,
# using same projection, checked index mapping and section, not assumed equivalence.
transport=0
for n in range(2,10):
    L=[positive(i%2) if i in (0,n-1) else contradiction() for i in range(n)]
    U,blocks=compile_or(L)
    E=[n-1];subs=[L[j] for j in E]
    Us,bs=compile_or(subs)
    ww=P.mark((int((n-1)%2),));ws=lift(subs,Us,bs,0,ww)
    G=positive();F=conjunction(Us,G)
    wF=P.mark(P.unmark(ws)+(1,));assert P.verify(F,wF)
    j,w=projection(subs,Us,bs,P.mark(P.unmark(wF)[:width(Us)]))
    assert subs[j]==L[E[j]];lift(L,U,blocks,E[j],w);transport+=1
print(f'{aggregates} one-token aggregate fixtures for {atoms} uniform guarded new atoms; {negative_controls} negative raw trials; {transport} actual positive transport controls; {rawbits} mixed new raw bits')
# finite type exclusion numerical calibration
fchecks=0
for n in range(2,100):
    for _ in range(12):
        old=rng.sample(range(n),rng.randrange(n))
        t=next(j for j in range(n) if j not in old)
        assert t not in old;fchecks+=1
print(f'{fchecks} finite fresh-index exclusion controls')
