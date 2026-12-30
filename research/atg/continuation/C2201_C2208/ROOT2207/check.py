"""Finite exact diagnostics of modular column cover and GLN rational lifting."""
from itertools import product
from fractions import Fraction
from pathlib import Path
import random,sys,math

def dot(a,b,M):return sum(x*y for x,y in zip(a,b))%M
def subgroup_generators(V,M):
    """Deliberately enumerate small finite subgroup; theorem needs existence only."""
    r=len(V[0])
    group={tuple(0 for _ in range(r))};gens=[]
    for j,v in enumerate(V):
        if v in group:continue
        old=len(group)
        group={tuple((x+k*y)%M for x,y in zip(a,v)) for a in group for k in range(M)}
        assert len(group)>=2*old
        gens.append(j)
    assert all(v in group for v in V)
    assert 2**len(gens)<=M**r
    return gens,group

def chain_ring_generators(V,p,s):
    M=p**s; r=len(V[0]); _,S=subgroup_generators(V,M)
    # Select actual basis columns for S/pS, not coordinatewise V mod p:
    # the latter can be identically zero even when S/pS is nontrivial.
    quotient_span={tuple(p*x%M for x in a) for a in S};ix=[]
    for j,v in enumerate(V):
        if v in quotient_span:continue
        old=len(quotient_span)
        quotient_span={tuple((x+k*y)%M for x,y in zip(a,v)) for a in quotient_span for k in range(p)}
        assert len(quotient_span)==p*old
        ix.append(j)
    assert quotient_span==S and len(ix)<=r
    if ix: assert subgroup_generators([V[j] for j in ix],M)[1]==S
    else: assert len(S)==1
    return ix

rng=random.Random(2207);count=0
for p,s in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1),(5,2)):
    M=p**s
    for r in (1,2,3):
        for _ in range(12):
            V=[tuple(rng.randrange(M) for _ in range(r)) for i in range(7)]
            U=[tuple(rng.randrange(M) for _ in range(r)) for i in range(6)]
            ix=chain_ring_generators(V,p,s)
            assert len(ix)<=r
            for u in U:
                assert any(dot(u,w,M)!=0 for w in V)==any(dot(u,V[j],M)!=0 for j in ix)
                count+=1
print("random prime-power factor row-cover controls",count)

cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
count=zero_mod_p=0
for n in (1,2,3,4):
    witnesses=list(product((0,1),repeat=n))
    # Formula x_i=sign, plus tautologies paying actual represented width n.
    # All are genuine historical marked formulas.  This is an easy restricted
    # family on purpose; not a claimed representation of arbitrary SAT.
    Fs=[]
    for i in range(n):
        for sign in (0,1):
            clauses=(((i,sign),),)+tuple(((j,0),(j,1)) for j in range(n))
            F=bytes(Q.mark(Q.N.encode_formula(clauses)))
            Fs.append((F,i,sign))
    for p,s in ((2,2),(2,4),(3,2),(5,2)):
        M=p**s; k=p**(s-1)
        V=[tuple(k*y for y in (1,)+w) for w in witnesses]
        ix=chain_ring_generators(V,p,s)
        assert len(ix)<=n+1
        for F,i,sign in Fs:
            u=[0]*(n+1)
            if sign:u[i+1]=1
            else:u[0]=1;u[i+1]=M-1
            row=[]
            for j,w in enumerate(witnesses):
                ok=bool(Q.val(F,bytes(Q.mark(w))))
                x=dot(u,V[j],M)
                assert x==k*int(ok)
                assert x%p==0
                row.append(ok);count+=1;zero_mod_p+=int(ok)
            assert any(row)==any(row[j] for j in ix)
print("actual marked Val modular witness rows",count,"positive entries invisible mod p",zero_mod_p)

# Lift canonical factors of a dyadic rank-one approximate modular half-I:
# All factors in [0,M), no entrywise reduction in rational lift.
count=0
for N in range(2,15):
    L=math.ceil(math.log2(16*N))
    s=L*(N-1)+1; M=2**s
    U=[2**(L*i) for i in range(N)]
    V=[2**(L*(N-1-j)) for j in range(N)]
    assert max(U+V)<M
    for i,j in product(range(N),repeat=2):
        P=U[i]*V[j]
        assert P<M*M
        a=Fraction(P,M)
        residue=P%M
        target=M//2 if i==j else 0
        delta=(residue-target)%M
        err=min(delta,M-delta)
        assert 16*N*err<=M
        assert abs(a)<=M
        assert err==0 or s>=math.ceil(math.log2(16*N))
        count+=1
print("exact factor lift and modular half-diagonal controls",count)
