"""Native monotone-context profile carry fixture, not a crypto/model proof."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from random import Random
import sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import CNF,N
sk=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=sk.public_key()
rng=Random(3289)

def enabled(i,s,j,m):
    # Width-paid context: an immutable true unit plus optionally a contradictory
    # unit. Monotone removal of the contradictory clause is real relaxation.
    return j==0 or s>=(m+1)**i//2

@lru_cache(None)
def query(i,s,j,m):
    f=[[(0,True)]]
    if not enabled(i,s,j,m): f.append([(0,False)])
    # Retain exact context bits in literal tautological headers.
    for q in range(max(1,((m+1)**i).bit_length())):
        f.append([(0,True),(0,False)] if s>>q&1 else [(0,False),(0,True)])
    return N.encode_formula(f)

def valid(i,s,m,v):
    return all(not v[j] or N.raw_verify(query(i,s,j,m),(v[m+j],)) for j in range(m))

def sign(raw,nonce):
    msg=len(raw).to_bytes(8,'little')+bytes(raw)+nonce
    sig=sk.sign(msg);pk.verify(sig,msg);return sig

@lru_cache(None)
def improvement(i,s,m,p):
    C=CNF(2*m)
    def NOT(a):return C.XOR(a,C.one)
    def OR(a,b):return C.XOR(C.XOR(a,b),C.AND(a,b))
    # Parse native source semantics specialized to this exact clause grammar:
    # each YES requires witness=true and no contradictory unit.
    for j in range(m):
        C.clauses.append([(j,False),(m+j,True)])
        if not enabled(i,s,j,m):C.clauses.append([(j,False)])
    dp=[C.one]+[C.zero]*m
    for j in range(m):
        dp=[OR(C.AND(dp[k],NOT(j)),C.AND(dp[k-1],j) if k else C.zero)
            for k in range(m+1)]
    C.clauses.append([(dp[a],True) for a in range(m+1) if a>p])
    C.clauses.extend([[(j,True),(j,False)]for j in range(C.next)])
    raw=N.encode_formula(C.clauses)
    vals=list(product((0,1),repeat=2*m))
    better=tuple(v for v in vals if valid(i,s,m,v) and sum(v[:m])>p)
    # Entire tiny witness space checked against actual native improvement CNF.
    for v in vals:
        assert N.raw_verify(raw,C.eval(v))==(v in better)
    return raw,better,len(vals)

def carry(d,m):
    zero=(0,)*(2*m);T=[zero]*d;ctx=[0]*d;oldctx=None
    steps=transfers=signs=checked=0
    for rev in range(d*m+1):
        s=0
        for i in range(d):
            if oldctx is not None:
                assert ctx[i]<=s
                if ctx[i]!=s:
                    assert valid(i,ctx[i],m,T[i])
                    assert valid(i,s,m,T[i])
                    transfers+=1
            ctx[i]=s
            assert valid(i,s,m,T[i])
            s=(m+1)*s+sum(T[i][:m])
        oldctx=tuple(ctx)
        rows=[]
        for i in range(d):
            raw,better,k=improvement(i,ctx[i],m,sum(T[i][:m]))
            nonce=rng.randbytes(128);sig=sign(raw,nonce);signs+=1;checked+=k
            rows.append((raw,better,nonce,sig))
        # Deliberately deepest index first, minimum score increment.
        selected=next((i for i in reversed(range(d)) if rows[i][1]),None)
        if selected is None:
            for i,(raw,better,nonce,sig) in enumerate(rows):
                assert not better
                assert sign(improvement(i,ctx[i],m,sum(T[i][:m]))[0],nonce)==sig
                assert all(bool(T[i][j])==enabled(i,ctx[i],j,m)for j in range(m))
            return (steps,transfers,signs,d,checked),tuple(T),tuple(ctx)
        old=sum(sum(t[:m])for t in T)
        T[selected]=min(rows[selected][1],key=lambda v:sum(v[:m]))
        assert sum(sum(t[:m])for t in T)>old
        steps+=1
    raise AssertionError

def no_carry(d):
    # Actual single known unit positive query in each evolving binary prefix.
    # Deepest-first exact-context dictionary can burn all 2^d-1 nodes.
    D={};seen=set();rawseen=set();steps=0
    while True:
        s=0;path=[]
        for i in range(d):
            key=(i,s);path.append(key);seen.add(key)
            raw=query(i,s,0,1);assert N.raw_verify(raw,(True,));rawseen.add(tuple(raw))
            s=2*s+int(key in D)
        k=next((k for k in reversed(path) if k not in D),None)
        if k is None:
            assert len(rawseen)==len(seen)
            return steps,len(seen)
        D[k]=True;steps+=1

def acceptance(d,m,T,topctx):
    ptop=tuple(sum(t[:m]) for t in T)
    final=(m+1)*topctx[-1]+ptop[-1]
    feasible=[]
    for bits in product((0,1),repeat=d*m):
        s=0;P=[]
        for i in range(d):
            v=bits[i*m:(i+1)*m]+(1,)*m
            if not valid(i,s,m,v):break
            p=sum(v[:m]);P.append(p)
            assert s<=topctx[i] and p<=ptop[i]
            s=(m+1)*s+p
        else:
            assert s<=final
            feasible.append((s,tuple(P)))
    # Genuine transcript witnesses include original unit witnesses; accepting FP
    # predicate arbitrary in y, monotone in accumulated context and profile.
    def B(y,s,p):
        return s+sum(p)>=(7*y)%(final+sum(ptop)+4)
    mask=[]
    for y in range(2*(final+sum(ptop)+4)):
        bit=B(y,final,ptop)
        assert bit==any(B(y,s,p)for s,p in feasible)
        mask.append(bit)
    t=next(i for i,p in enumerate(mask)if not p)
    lo=0;hi=t
    while hi-lo>1:
        mid=(lo+hi)//2
        if B(mid,final,ptop):lo=mid
        else:hi=mid
    assert hi==lo+1 and mask[lo] and not mask[hi]
    print("native globally dominated feasible profiles",len(feasible),
          "uniform y evaluations",len(mask),"adjacent",lo,hi)

for d,m in [(3,2),(5,2),(6,1)]:
    counts,T,ctx=carry(d,m)
    print("actual monotone carry blocks",d,"batch",m,
          "updates/transfers/tentative signs/final reproduced/Val candidate uses",counts)
    if d<=3:acceptance(d,m,T,ctx)
for d in range(1,7):
    a,b=no_carry(d);assert a==b==2**d-1
    print("actual no-carry deepest context fixture",d,a,b,"carry cap",d)
print("distinct actual improvement rows",improvement.cache_info().misses,
      "distinct literal source raws",query.cache_info().misses)
