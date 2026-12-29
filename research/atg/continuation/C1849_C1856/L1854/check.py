from itertools import product
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import importlib.util,sys,random
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
spec=importlib.util.spec_from_file_location('proofkeys1854',p)
P=importlib.util.module_from_spec(spec);sys.modules[spec.name]=P;spec.loader.exec_module(P)
rng=random.Random(1854)
rows=set(product((0,1),repeat=2))

def lex_path(tabs,start):
    viable=[set() for _ in range(len(tabs)+1)];viable[-1]={0,1}
    for i in reversed(range(len(tabs))):
        viable[i]={x for x in (0,1) if any((x,y) in tabs[i] for y in viable[i+1])}
    if start not in viable[0]:return None
    q=[start]
    for i,T in enumerate(tabs):q.append(min(y for y in viable[i+1] if (q[-1],y) in T))
    return tuple(q)

# Exact support DP controls.
checks=0
for n in range(1,8):
    for _ in range(100):
        T=[{r for r in rows if rng.randrange(2)} for j in range(n)];s=rng.randrange(2)
        valid=[q for q in product((0,1),repeat=n+1) if q[0]==s and all((q[i],q[i+1]) in T[i] for i in range(n))]
        assert lex_path(T,s)==(min(valid) if valid else None);checks+=1

# Exact cluster projection. Each cluster's hidden b is alias-specific; masks are actual.
def local(active,r,alias):
    table={};full=set()
    for q0,b,q1,x,y,z in product((0,1),repeat=6):
        mask=(x,y,z)
        if not (x or y) or any(v and not ok for v,ok in zip(mask,active)):continue
        if b != q0^alias or q1 != b^alias^((x&y)|z)^r:continue
        full.add((q0,q1,b));table.setdefault((q0,q1),(mask,b))
    assert set(table)=={(q0,q1) for q0,q1,b in full}
    for (q0,q1),(mask,b) in table.items():
        x,y,z=mask
        assert b==q0^alias and q1==b^alias^((x&y)|z)^r
    return table,full

sk=Ed25519PrivateKey.generate();pk=sk.public_key()
fixtures=0;rounds=0;failures=0;profiles=0;normalized=0;fallbacks=0;sigchecks=0;rawbits=0;projections=0;diff_hidden=0;maxP=0;max_fail=0
for n,trials in ((2,45),(5,25),(14,8),(36,3)):
    for trial in range(trials):
        R=[rng.randrange(2) for _ in range(n)];s=rng.randrange(2)
        qstar=[s]
        for r in R:qstar.append(qstar[-1]^r)
        qstar=tuple(qstar);cap=4*n;maxP=max(maxP,cap)
        U=[set(rows) for _ in range(n)];removed=set();seen=set();candidates=set();f=0
        C=tuple(((3*i,1),(3*i+1,1)) for i in range(n))+tuple(((j,0),(j,1)) for j in range(3*n))
        F=P.encode(C);rawbits+=len(F)
        keys=[P.encode((((j,1),),((j,0),))) for j in range(3*n)]
        # All-active vs actual single-choice aliases share q but latent b differs.
        for i,r in enumerate(R):
            T0,B0=local((1,1,1),r,0);T1,B1=local((1,1,1),r,1)
            assert T0.keys()==T1.keys() and not(B0&B1);diff_hidden+=1
        # Arbitrary online availability sequence, finally repeat restrictive aliases
        # until every remaining candidate is genuinely obtainable. Future aliases
        # unknown; cannot precompute intersection based on forthcoming data.
        stream=[[(1,1,1)]*n]+[[rng.choice([(1,0,0),(0,1,0),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]) for _ in range(n)] for _ in range(n+7)]
        stream += [[(1,0,0)]*n for _ in range(cap+1)]
        for k,active in enumerate(stream):
            alias=[rng.randrange(2) for _ in range(n)]
            local_data=[local(a,r,h) for a,r,h in zip(active,R,alias)];T=[x[0] for x in local_data]
            projections+=sum(len(t) for t in T)
            assert all((qstar[i],qstar[i+1]) in T[i] for i in range(n))
            q=lex_path(U,s);assert q is not None;candidates.add(q)
            bad=[i for i in range(n) if (q[i],q[i+1]) not in T[i]]
            if bad:
                i=bad[0];r=(q[i],q[i+1]);assert r in U[i] and (i,r) not in removed
                U[i].remove(r);removed.add((i,r));f+=1;fallbacks+=1
                chosen=lex_path(T,s);assert chosen is not None
                assert all((qstar[i],qstar[i+1]) in U[i] for i in range(n))
            else:
                chosen=q;normalized+=1
            # genuine actual mask projection/lift and signature verification
            m=[T[i][(chosen[i],chosen[i+1])] for i in range(n)]
            mask=tuple(v for block,b in m for v in block)
            assert P.verify(F,P.mark(mask))
            for j,v in enumerate(mask):
                if v:
                    assert active[j//3][j%3]
                    msg=repr(keys[j]).encode()+b'/active/'+str((n,trial,k,j)).encode()
                    sig=sk.sign(msg);pk.verify(sig,msg);sigchecks+=1
            observed=[s]
            for i,((x,y,z),b) in enumerate(m):
                assert b==observed[-1]^alias[i]
                observed.append(b^alias[i]^((x&y)|z)^R[i])
            assert tuple(observed)==chosen;seen.add(chosen);rounds+=1
        assert f<=cap and len(candidates)<=f+1 and len(seen)<=2*f+1
        # restrictive final alias repeated >4n ensures eventually true canonical target qstar.
        assert lex_path(U,s)==qstar
        max_fail=max(max_fail,f);failures+=f;profiles+=len(seen);fixtures+=1
print(f'{checks} exact support path DP controls; {fixtures} actual adaptive fixtures, {rounds} real replies, {normalized} normalized, {fallbacks} verified fallback, {failures} distinct row deletions, {profiles} aggregate profile counts, max P={maxP}, max failed rows={max_fail}')
print(f'{projections} exact projected local entries, {diff_hidden} identical-q/disjoint-hidden support confirmations; {sigchecks} real selected active signature checks, {rawbits} marked raw bits')

# Pathwise modes do not bound all counterfactual nonce-dependent final modes.
warning=0
for n in range(1,11):
    final=set();first=set()
    for secret in product((0,1),repeat=n):
        U=[{0,1} for i in range(n)];count=0
        q=tuple(min(S) for S in U)
        while q!=secret:
            i=next(i for i in range(n) if q[i]!=secret[i]);U[i].remove(q[i]);count+=1
            q=tuple(min(S) for S in U)
            if count==1:first.add(q)
        if count==0:first.add(q)
        assert count<=n;final.add(q);warning+=1
    assert len(final)==2**n and len(first)==n+1
print(f'{warning} counterfactual mode histories; per-state one-row outcomes <= n+1 but final modes 2^n')

# Actual constant-width source reduction for exact maximal common row.
reduction=0;assign_checks=0
F=P.encode((((0,1),(1,1)),))
for _ in range(120):
    n=rng.randrange(1,6);H=[tuple((rng.randrange(n),rng.randrange(2)) for i in range(3)) for j in range(rng.randrange(1,11))]
    common={0,1};sat=False
    for a in product((0,1),repeat=n):
        good=all(any(a[j]==bit for j,bit in c) for c in H);sat |= good
        opts=set()
        for x,y in product((0,1),repeat=2):
            if x and good:continue
            if P.verify(F,P.mark((x,y))):opts.add(y)
        assert 1 in opts and (0 in opts)==(not good)
        common &= opts;assign_checks+=1
    assert (0 in common)==(not sat);reduction+=1
print(f'{reduction} maximal-common-row reductions; {assign_checks} genuine marked assignment-dependent availability controls')
