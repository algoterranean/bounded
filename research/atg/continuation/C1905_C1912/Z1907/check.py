"""Actual raw collective polarity-debt controls.
Tiny diagnostic record slots expand to actual Ed25519 signatures on exact
base/comparator literals. Truth-table CNF for slots is not an Ed25519 Cook
compiler; finite tests audit actual branch/guard lifts and projected debt
violations, not computational hardness or a nonstandard model.
"""
from pathlib import Path
import importlib.util,sys,itertools,random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('raw1907',p)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1907);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
S=dict(fixtures=0,branch_raw_checks=0,debt_literals=0,rawbits=0,signature_checks=0,
       debt_lifts=0,old_hull_fresh=0,old_hull_hidden=0,feasible_repairs=0,
       forbidden_repairs=0,fresh_debt_projection=0,hidden_debt_projection=0,
       proper_subfamily_repairs=0,affine_consistency_checks=0,affine_rank=0)
def G(y):return a.encode(tuple(((j,((y^3)>>j)&1),) for j in range(2)))
def wG(y):return tuple(((y^3)>>j)&1 for j in range(2))
def less(F,w):
    n=len(w);cs=list(a.parse(F));ss=range(n,2*n);cs.append(tuple((s,1) for s in ss))
    for i,s in enumerate(ss):
        if w[i]==0:cs.append(((s,0),));continue
        cs.append(((s,0),(i,0)));cs.extend(((s,0),(j,w[j])) for j in range(i))
    return a.encode(tuple(cs))
def sign(F):
    v=sk.sign(bytes(F));pk.verify(v,bytes(F));S['signature_checks']+=1;return v
def verify(F,s):
    pk.verify(s,bytes(F));S['signature_checks']+=1
def truthclauses(ids,accept):
    return tuple(tuple((i,1-b) for i,b in zip(ids,x)) for x in itertools.product((0,1),repeat=len(ids)) if not accept(x))
def gaussian(A,m):
    B={};contr=False
    for x,b in A:
        while x:
            j=x.bit_length()-1
            if j in B:u,v=B[j];x^=u;b^=v
            else:B[j]=(x,b);break
        else:
            if b:contr=True
    if contr:return None,len(B)
    y=0
    for j,(x,b) in sorted(B.items()):
        if (x&y).bit_count()%2!=b:y^=1<<j
    return tuple((y>>j)&1 for j in range(m)),len(B)
def fixture(m,kind):
    ys=rng.sample(range(4),m);F=[G(y) for y in ys];w=[wG(y) for y in ys]
    L=[less(f,z) for f,z in zip(F,w)]
    assert len(set(F+L))==2*m
    sigF=[sign(f) for f in F];sigL=[sign(l) for l in L]
    # Four-bit diagnostic demand word (tag, two raw candidate bits, slot).
    # slot 0 expands to actual base signature, slot 1 to genuine comparator.
    def record(i,b):return (0,0,0,0) if b==0 else (1,*w[i],1)
    def D(i,d):
        tag=d[0];z=d[1:3];slot=d[3]
        if tag==0:
            if z!=(0,0) or slot!=0:return False
            verify(F[i],sigF[i]);return True
        if slot!=1 or not a.verify(F[i],a.mark(z)):return False
        verify(less(F[i],z),sigL[i]);return True
    base=[]
    for i in range(m):
        C=truthclauses(tuple(range(4)),lambda d,i=i:D(i,d))
        B=a.encode(C);base.append(B)
        for d in itertools.product((0,1),repeat=4):
            assert a.verify(B,a.mark(d))==D(i,d)
            S['branch_raw_checks']+=1
    # Each actual debt is an explicit raw bounded-demand pack query
    # conjoined with branch-pattern or affine violation guard.
    if kind=='chain':
        specs=[('pattern',((0,0),)),('pattern',((m-1,1),))]
        specs += [('pattern',((i,1),(i+1,0))) for i in range(m-1)]
    elif kind=='cube':
        specs=[('pattern',tuple(enumerate(b))) for b in itertools.product((0,1),repeat=m)]
    elif kind=='affine_bad':
        specs=[('affine',(1,0)),('affine',(1<<(m-1),1))]
        specs += [('affine',((1<<i)|(1<<(i+1)),0)) for i in range(m-1)]
    elif kind=='affine_good':
        specs=[('affine',((1<<i)|(1<<(i+1)),i%2)) for i in range(m-1)]
    else:raise ValueError(kind)
    def guard(spec,b):
        typ,p=spec
        if typ=='pattern':return all(b[i]==v for i,v in p)
        x,r=p;return (sum(b[i] for i in range(m) if x>>i&1)%2)!=r
    Ts=[]
    for j,spec in enumerate(specs):
        # Unique width-preserving tautological marker for each exact debt.
        C=[((0,0),(0,1))]*(j+1)
        for i,B in enumerate(base):
            C.extend(tuple((4*i+v,b) for v,b in cl) for cl in a.parse(B))
        C.extend(truthclauses(tuple(4*i for i in range(m)),lambda b,spec=spec:guard(spec,b)))
        T=a.encode(tuple(C));assert T not in F+L and T not in Ts;Ts.append(T)
    signed={i:sign(T) for i,T in enumerate(Ts)}
    S['debt_literals']+=len(Ts);S['rawbits']+=sum(map(len,Ts))
    masks=list(itertools.product((0,1),repeat=m));plans={b:tuple(t for i,v in enumerate(b) for t in record(i,v)) for b in masks}
    for b in masks:
        z=plans[b]
        for i,T in enumerate(Ts):
            accepts=a.verify(T,a.mark(z));assert accepts==guard(specs[i],b)
            if not accepts:continue
            S['debt_lifts']+=1;verify(T,signed[i])
            # In the old hull no original sig/seed exists. Every genuine
            # accepted debt assignment projects to real unissued sig or
            # unavailable preimage. Diagnostic slots represent ambient data.
            for j,v in enumerate(b):
                if v==0:
                    verify(F[j],sigF[j]);S['old_hull_fresh']+=1;break
                if v==1:
                    assert a.verify(F[j],a.mark(w[j]));S['old_hull_hidden']+=1;break
    feasible=[b for b in masks if not any(guard(s,b) for s in specs)]
    for b in masks:
        # Extension candidate: actual old debt sigs + sigF_i for negatives
        # or actual seed/comp sig for positives. No opposite leaf supplied.
        issued=set(Ts)|{(F[i] if v==0 else L[i]) for i,v in enumerate(b)}
        known_seed={i for i,v in enumerate(b) if v==1}
        assert all(D(i,record(i,v)) for i,v in enumerate(b))
        if b not in feasible:
            t=next(j for j,s in enumerate(specs) if guard(s,b))
            assert a.verify(Ts[t],a.mark(plans[b]));S['forbidden_repairs']+=1;continue
        S['feasible_repairs']+=1
        for i,T in enumerate(Ts):
            for t in masks:
                if not guard(specs[i],t):continue
                z=plans[t];assert a.verify(T,a.mark(z))
                j=next(j for j in range(m) if t[j]!=b[j])
                if t[j]==0:
                    assert F[j] not in issued;verify(F[j],sigF[j]);S['fresh_debt_projection']+=1
                else:
                    assert j not in known_seed and a.verify(F[j],a.mark(w[j]));S['hidden_debt_projection']+=1
    if kind in ('chain','cube','affine_bad'):
        assert not feasible
        for j,T in enumerate(Ts):
            b=next(b for b in masks if all(i==j or not guard(s,b) for i,s in enumerate(specs)))
            # all other actual signed literals preserved while this one
            # is omitted; actual complete demand pack meets others.
            assert all(i==j or not a.verify(U,a.mark(plans[b])) for i,U in enumerate(Ts))
            assert a.verify(T,a.mark(plans[b]));S['proper_subfamily_repairs']+=1
    if kind.startswith('affine'):
        mask,rank=gaussian([spec[1] for spec in specs],m)
        assert (mask is None)==(not feasible)
        if mask is not None:assert mask in feasible and len(feasible)==2**(m-rank)
        S['affine_consistency_checks']+=1;S['affine_rank']+=rank
    S['fixtures']+=1
for m,kind in [(2,'chain'),(3,'chain'),(4,'chain'),(2,'cube'),(3,'cube'),(4,'affine_bad'),(4,'affine_good')]:
    fixture(m,kind)
print(S)
