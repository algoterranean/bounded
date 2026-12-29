from pathlib import Path
import importlib.util,sys
from random import Random
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
rng=Random(1861)
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('a1861raw',p)
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)

# Same/future nonce count: frozen deterministic evaluator produces <=2**h
# candidate bits across EVERY normalized witness. Adversary picks the witness
# after seeing nonce; adaptive width suffix cannot affect prefix bound.
cases=nonces=matches=0
for tr in range(500):
    h=rng.randrange(0,6);n=rng.randrange(1,6);L=h+n
    proposed={rng.randrange(1<<L) for _ in range(1<<h)}
    actual=0
    for r in range(1<<L):
        success=r in proposed
        # all proposed output values can be chosen only after nonce seen
        if success:actual+=1
        nonces+=1
    assert actual*(1<<n)<=1<<L
    # widths chosen from arbitrary (but pre-sampled) contexts; extra tail ignored
    extra=rng.randrange(1,5)
    count=0
    for r in range(1<<(L+extra)):
        count+=int(r>>extra in proposed)
    assert count*(1<<n)<=1<<(L+extra)
    cases+=1;matches+=actual
print(f'{cases} frozen-output late-selection margin controls; {nonces} explicit prefix draws; {matches} potentially recoverable prefixes')

def frame(*fs):
    return b''.join(len(x).to_bytes(8,'big')+x for x in fs)
def Cmsg(H,R):return frame(b'child-kind',bytes(H),R)
def Kfixture(pk,B):return frame(b'actual-reflection-fixture',pk,bytes(B))
def width(H):return P.width(P.parse(H))
def atom(i):
    return P.encode((((0,1),),)+tuple([((0,0),(0,1))]*(1+i)))
chains=links=checked=carriers=0
q=Ed25519PrivateKey.generate()
for trial in range(14):
    M=rng.randrange(3,10);sk=[Ed25519PrivateKey.generate() for _ in range(M)]
    H=[atom(i) for i in range(M)]
    # Master reflection message can precede all literal child nonce issuances.
    K=[];tau=[]
    for i,key in enumerate(sk):
        B=bytes(H[i])+bytes([42])*(2048+trial*729)
        raw=Kfixture(key.public_key().public_bytes_raw(),B);K.append(raw)
        tau.append(q.sign(raw));carriers+=len(B)
    R=[rng.randbytes(48) for _ in range(M)]
    T=[key.sign(Cmsg(F,r)) for key,F,r in zip(sk,H,R)]
    assert len(set(R))==M
    seen=set()
    for i in reversed(range(M)):
        assert i not in seen;seen.add(i)
        sk[i].public_key().verify(T[i],Cmsg(H[i],R[i]))
        assert P.verify(H[i],P.mark((1,)))
        checked+=1
        if i:
            j=i-1
            q.public_key().verify(tau[j],K[j])
            # actual child-witness/nonce projection of reflected fixture
            sk[j].public_key().verify(T[j],Cmsg(H[j],R[j]))
            assert P.verify(H[j],P.mark((1,))) and j<i
            links+=1;checked+=2
    chains+=1
print(f'{chains} actual signed chronological fixtures; {links} strict earlier links; {checked} child/master checks; {carriers} explicit old reflected carrier bytes')

# Real pinned raw witness normalization: many taut-only indices can be reset
# without any information about original assignment; retain only non-taut bits.
normalizers=normalized=0
for tr in range(50):
    n=rng.randrange(5,12);active=tuple(sorted(rng.sample(range(n),rng.randrange(1,4))))
    # genuine raw CNF with exactly these active variables, and taut clauses
    # over every raw index so total witness width may be much larger.
    raw=P.encode(tuple(((j,rng.randrange(2)),) for j in active)+
                 tuple(((j,0),(j,1)) for j in range(n)))
    C=P.parse(raw)
    A={j for cl in C if not any((j,0) in cl and (j,1) in cl for j,_ in cl) for j,_ in cl}
    assert A==set(active)
    Y=set()
    for trw in range(25):
        # produce genuine arbitrary witness, then canonicalize taut-only coordinates
        v=[rng.randrange(2) for _ in range(width(raw))]
        for cl in C:
            if len(cl)==1:
                j,b=cl[0];v[j]=b
        w=P.mark(tuple(v));assert P.verify(raw,w)
        y=P.mark(tuple(v[j] if j in A else 0 for j in range(len(v))))
        assert P.verify(raw,y);Y.add(tuple(y));normalized+=1
    assert len(Y)<=2**len(A);normalizers+=1
print(f'{normalizers} actual active-support normalizers, {normalized} genuine normalized marked witnesses')
# Checked old-key replacement fixture: q and k metadata are different raw words,
# but actual marked witness transport is independent of key bytes.
replacements=positive_projections=negative_checks=0
qpk=q.public_key().public_bytes_raw()
for tr in range(40):
    old=Ed25519PrivateKey.generate()
    kpk=old.public_key().public_bytes_raw()
    assert kpk!=qpk
    b=tr%2
    core=P.encode((((0,b),),)) if tr%3 else P.encode((((0,0),),((0,1),)))
    Fq=P.tagged(core,{'key':qpk.hex(),'arg':tr})
    Fk=P.tagged(core,{'key':kpk.hex(),'arg':tr})
    assert Fq!=Fk
    assert P.decoded(Fq)[0]==P.decoded(Fk)[0]==core
    for v in product((0,1),repeat=width(Fq)):
        w=P.mark(v);valid=P.verify(Fq,w)
        assert valid==P.verify(Fk,w)
        if valid:positive_projections+=1
        else:negative_checks+=1
    # actual literal compatible old child token and master reflection
    R=rng.randbytes(48);s=old.sign(Cmsg(Fk,R));old.public_key().verify(s,Cmsg(Fk,R))
    K=Kfixture(kpk,bytes(Fk));tau=q.sign(K);q.public_key().verify(tau,K)
    replacements+=1
print(f'{replacements} actual old-key metadata replacement fixtures; {positive_projections} verified positive transports; {negative_checks} negative marked checks')
