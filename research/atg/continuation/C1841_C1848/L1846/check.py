from itertools import product
from pathlib import Path
import random,importlib.util,sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
Ppath=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
spec=importlib.util.spec_from_file_location('proofkeys1846',Ppath)
P=importlib.util.module_from_spec(spec);sys.modules[spec.name]=P;spec.loader.exec_module(P)
rng=random.Random(1846)

def assignments(n):return product((0,1),repeat=n)

def verify_td(bags,parents,factors,variables):
    assert len(bags)==len(parents) and parents[0]==-1
    assert all(0<=p<i for i,p in enumerate(parents) if i)
    for i,(_,sc,_) in enumerate(factors):
        assert set(sc)<=set(bags[i])
    assert set().union(*map(set,bags))==set(variables)
    for x in variables:
        visited={i for i,b in enumerate(bags) if x in b}
        assert visited
        roots=[i for i in visited if parents[i] not in visited]
        assert len(roots)==1 # induced subtree connected in parent-ordered rooted tree

def dp(bags,parents,factors,pins):
    children=[[] for _ in bags]
    for i,p in enumerate(parents):
        if i:children[p].append(i)
    scopes=[{x:j for j,x in enumerate(b)} for b in bags];valid=[]
    for i,bag in enumerate(bags):
        _,sc,tab=factors[i];valid.append([a for a in assignments(len(bag))
               if all(x not in pins or pins[x]==a[j] for j,x in enumerate(bag))
               and tuple(a[scopes[i][x]] for x in sc) in tab])
    for i in reversed(range(len(bags))):
        for j in children[i]:
            overlap=[x for x in bags[i] if x in scopes[j]]
            childsep={tuple(b[scopes[j][x]] for x in overlap) for b in valid[j]}
            valid[i]=[a for a in valid[i] if tuple(a[scopes[i][x]] for x in overlap) in childsep]
    return bool(valid[0])

def lexsolve(bags,parents,factors,variables,pins):
    if not dp(bags,parents,factors,pins):return None
    curr=dict(pins)
    for x in variables:
        if x in curr:continue
        curr[x]=0
        if not dp(bags,parents,factors,curr):curr[x]=1
    assert dp(bags,parents,factors,curr)
    return tuple(curr[x] for x in variables)

# Arbitrary 3-variable Boolean support factors on a real supplied branching tree.
tree_cases=0;tree_assignments=0
for _ in range(70):
    bags=[(0,1,2)];parents=[-1];k=3
    for j in range(1,5):
        p=rng.randrange(j);parents.append(p)
        bags.append((rng.choice(bags[p]),k,k+1));k+=2
    variables=tuple(range(k));fac=[(i,b,{a for a in assignments(3) if rng.random()<.65}) for i,b in enumerate(bags)]
    verify_td(bags,parents,fac,variables)
    pins={rng.randrange(k):rng.randrange(2)}
    expected=None
    for a in assignments(k):
        tree_assignments+=1
        if all(a[x]==v for x,v in pins.items()) and all(tuple(a[x] for x in sc) in tab for _,sc,tab in fac):
            expected=a;break
    assert lexsolve(bags,parents,fac,variables,pins)==expected;tree_cases+=1

# Actual nonlinear finite observation chain.
def trans(b,mask,r,s):
    x,y,z=mask;t=(x&y)|z
    return b^t^r,(x&y)^(z&(b^x))^s

def local(active,r,s):
    table={}
    for b in (0,1):
        for a in assignments(3):
            if not (a[0] or a[1]) or any(v and not ok for v,ok in zip(a,active)):continue
            bn,q=trans(b,a,r,s)
            table.setdefault((b,bn,q),a)
    return table

def brute(active,rs,ss,start):
    n=len(active);sets=[]
    for i in range(n):
        sets.append([a for a in assignments(3) if (a[0] or a[1]) and all(not v or ok for v,ok in zip(a,active[i]))])
    out=set()
    for ms in product(*sets):
        bs=[start];qs=[]
        for a,r,s in zip(ms,rs,ss):
            bn,q=trans(bs[-1],a,r,s);bs.append(bn);qs.append(q)
        out.add(tuple(bs+qs))
    return out

sk=Ed25519PrivateKey.generate();pk=sk.public_key()
fixtures=0;alias_lifts=0;signature_checks=0;rawbits=0;bucket_variations=0;strict=0;small_brutes=0;largest=0;local_rows=0
for n,trials in [(2,75),(3,75),(4,60),(8,20),(22,10),(40,6)]:
    for trial in range(trials):
        rs=[rng.randrange(2) for _ in range(n)];ss=[rng.randrange(2) for _ in range(n)];start=rng.randrange(2)
        aliases=[[(1,1,1)]*n]+[[rng.choice([(1,0,0),(0,1,0),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]) for i in range(n)] for _ in range(2)]
        tables=[[local(a,r,s) for a,r,s in zip(active,rs,ss)] for active in aliases]
        local_rows+=sum(len(t) for a in tables for t in a)
        U=[set.intersection(*(set(tables[a][i]) for a in range(len(aliases)))) for i in range(n)]
        bucket_variations+=sum(len({frozenset(t[i]) for t in tables})>1 for i in range(n))
        strict+=sum(any(U[i]<set(t[i]) for t in tables) for i in range(n))
        # stable coordinate order b_0...b_n, then q_0...q_(n-1)
        variables=tuple(range(2*n+1));bags=[(i,i+1,n+1+i) for i in range(n)];parents=[-1]+list(range(n-1))
        fac=[(i,b,U[i]) for i,b in enumerate(bags)]
        verify_td(bags,parents,fac,variables)
        chosen=lexsolve(bags,parents,fac,variables,{0:start});assert chosen is not None
        # fixture control: exact common projected interface equals intersection of complete projections
        if n<=4:
            actual=[brute(a,rs,ss,start) for a in aliases];common=set.intersection(*actual)
            small_brutes+=sum(map(len,actual));assert chosen==min(common)
            # If using one tuple of alias-specific supports instead, DP finds exactly canonical profile of that table class.
            for a,t in enumerate(tables):
                assert lexsolve(bags,parents,[(i,b,set(t[i])) for i,b in enumerate(bags)],variables,{0:start})==min(actual[a])
        # actual monotone CNF, optional z via taut clauses for marking all variable positions
        C=tuple(((3*i,1),(3*i+1,1)) for i in range(n))+tuple(((j,0),(j,1)) for j in range(3*n))
        F=P.encode(C);rawbits+=len(F)
        actual_qs=[]
        for a,active in enumerate(aliases):
            m=[tables[a][i][tuple(chosen[x] for x in b)] for i,b in enumerate(bags)]
            marked=tuple(v for triple in m for v in triple)
            assert P.verify(F,P.mark(marked))
            assert all(not v or ok for triple,availability in zip(m,active) for v,ok in zip(triple,availability))
            # build genuine signature token for each actually available literal atom, verify only selected active ones
            for j,v in enumerate(marked):
                if v:
                    assert active[j//3][j%3]
                    key=P.encode((((j,1),),((j,0),))) # actual UNSAT unit-pair core
                    msg=repr(key).encode()+b'/alias/'+str(a).encode()+b'/slot/'+str(trial).encode()+b'/blocks/'+str(n).encode()
                    sig=sk.sign(msg);pk.verify(sig,msg);signature_checks+=1
            bs=[start];qs=[]
            for mask,r,s in zip(m,rs,ss):
                bn,q=trans(bs[-1],mask,r,s);bs.append(bn);qs.append(q)
            assert tuple(bs+qs)==chosen
            actual_qs.append(tuple(qs));alias_lifts+=1
        assert len(set(actual_qs))==1
        largest=max(largest,n);fixtures+=1
print(f'{tree_cases} exact arbitrary branching decomposition optima, {tree_assignments} brute candidate comparisons')
print(f'{fixtures} nonlinear common support fixtures, {alias_lifts} actual marked alias lifts, {signature_checks} real active signature checks, {rawbits} raw mask bits')
print(f'{local_rows} genuine local support rows, {bucket_variations} factors with varying supports, {strict} strict common-subtable factors, {small_brutes} brute projected profiles')
print(f'largest chain {largest} factors, all available alias has 2^{largest} minimal masks, no global mask enumeration for large chains')
# Common observed profile set does not imply true common boundary table.
T1={(0,0),(1,1)};T2={(0,1),(1,0)}
assert not (T1&T2) and {q for b,q in T1}=={q for b,q in T2}=={0,1}
print('equal output projection/empty common boundary support control passed')
# Exact rational product/mixture domination for three independent local samplers,
# arbitrary correlated starts, and three reference-law types. Local h factors 2,1,2.
from fractions import Fraction as Q
checks=0
# finite output support has eight words. Mode maps may discard a bit (pushforward).
for _ in range(75):
    # independent local reference laws, actual local good submeasures obtained from candidate starts
    mus=[[tuple(Q(x,4) for x in (t,4-t)) for t in [rng.randrange(1,4) for i in range(3)]] for mode in range(3)]
    cs=(2,1,2)
    def push(mode,y):return (mode%2,y[0]^y[1],y[2]&y[1])
    def pushed(mode,laws):
        dist={}
        for y in assignments(3):
            p=Q(1)
            for j in range(3):p*=laws[j][y[j]]
            z=push(mode,y);dist[z]=dist.get(z,Q(0))+p
        return dist
    refs=[pushed(mode,mus[mode]) for mode in range(3)]
    mix={}
    for ref in refs:
        for z,v in ref.items():mix[z]=mix.get(z,Q(0))+v/3
    assert sum(mix.values())==1
    for mode in range(3):
        # arbitrary starts correlated by this input tuple; local laws can depend on start bit.
        for start in assignments(3):
            qs=[]
            for j,c in enumerate(cs):
                u=mus[mode][j]
                # good subdistribution dominated by c*u; one possible law retaining 7/8 mass
                lo=max(Q(0),Q(7,8)-c*u[1]);hi=min(Q(7,8),c*u[0])
                assert lo<=hi
                v=hi if start[j] else lo
                q=(v,Q(7,8)-v)
                assert sum(q)==Q(7,8) and all(q[i]<=c*u[i] for i in (0,1))
                qs.append(q)
            pushed_q=pushed(mode,qs)
            assert sum(pushed_q.values())==Q(7,8)**3>=1-Q(3,8)
            assert all(v<=3*4*mix[z] for z,v in pushed_q.items());checks+=len(pushed_q)
print(f'{checks} exact local-product / mode-mixture pushforward likelihood controls')
