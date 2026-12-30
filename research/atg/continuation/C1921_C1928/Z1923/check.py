"""Actual repeated raw-key mixed-prime witness decoder.
No SAT solver in decoder: local clause truth groups, affine relations, forced
coordinates, deterministic seed index schedule, and ordinary raw Val.
Finite exhaustive oracle only audits small cases.
"""
from pathlib import Path
import importlib.util,sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('raw1923',p)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1923)
S=dict(fixtures=0,rawbits=0,groups=0,affine_rows=0,reconstructed=0,actual_val=0,
       rejected=0,crossprime_strict=0,seed_bits=0,max_single_rankgap=0,
       saturation_tests=0,force_steps=0,arbitrary_raw_cases=0,arbitrary_raw_assignments=0,local_contradictions=0)
def truthclauses(ids,accept):
    return tuple(tuple((i,1-b) for i,b in zip(ids,v)) for v in itertools.product((0,1),repeat=len(ids)) if not accept(v))
def rref(A,n,p):
    B=[list(x) for x in A];j=0;pv=[]
    for k in range(n):
        i=next((i for i in range(j,len(B)) if B[i][k]%p),None)
        if i is None:continue
        B[j],B[i]=B[i],B[j];inv=pow(B[j][k]%p,-1,p);B[j]=[x*inv%p for x in B[j]]
        for i in range(len(B)):
            if i==j:continue
            t=B[i][k]%p
            if t:B[i]=[(x-t*y)%p for x,y in zip(B[i],B[j])]
        pv.append(k);j+=1
    return B,pv
def affine(A,b,n,p):
    R,pv=rref([list(x)+[y] for x,y in zip(A,b)],n,p)
    if any(not any(row[:n]) and row[n] for row in R):return None
    seed=[0]*n
    for i,j in enumerate(pv):seed[j]=R[i][n]
    K=[]
    for k in range(n):
        if k in pv:continue
        v=[0]*n;v[k]=1
        for i,j in enumerate(pv):v[j]=-R[i][k]%p
        K.append(tuple(v))
    return tuple(seed),K
def extract(F,primes=(2,3)):
    C=a.parse(F);vs=tuple(dict.fromkeys(i for cl in C for i,_ in cl));loc={v:j for j,v in enumerate(vs)}
    groups={}
    for cl in C:
        ids=tuple(sorted(v for v,s in cl))
        if len(ids)>4 or not ids or len(set(ids))!=len(ids):continue
        groups.setdefault(ids,[]).append(cl)
    sys={p:([],[]) for p in primes}
    for ids,cs in groups.items():
        m=len(ids);z=[]
        for bits in itertools.product((0,1),repeat=m):
            x=dict(zip(ids,bits))
            if all(any(x[v]==b for v,b in cl) for cl in cs):z.append(bits)
        if not z:return vs,None
        S['groups']+=1
        for p,(A,b) in sys.items():
            D=[[(x-y)%p for x,y in zip(t,z[0])] for t in z[1:]]
            _,ann=affine(D,[0]*len(D),m,p)
            for row in ann:
                out=[0]*len(vs)
                for v,y in zip(ids,row):out[loc[v]]=y
                A.append(out);b.append(sum(x*y for x,y in zip(row,z[0]))%p)
                assert all(sum(x*y for x,y in zip(row,t))%p==b[-1] for t in z)
                S['affine_rows']+=1
    return vs,sys
def forces(A,n,p,known):
    extra=[[int(j==i) for j in range(n)] for i in sorted(known)]
    _,K=affine(A+extra,[0]*(len(A)+len(extra)),n,p)
    return {i for i in range(n) if all(k[i]==0 for k in K)}
def schedule(sys,n):
    known=set();steps=[];seeds=[]
    while len(known)<n:
        new=False
        for p,(A,b) in sys.items():
            forced=sorted(forces(A,n,p,known)-known)
            if forced:steps.append((p,forced));known.update(forced);new=True
        if not new:
            i=min(set(range(n))-known);seeds.append(i);steps.append((0,[i]));known.add(i)
    return seeds,steps
def decode(F,vs,sys,seeds,steps,advice):
    n=len(vs);known={}
    assert len(seeds)==len(advice);guess=dict(zip(seeds,advice))
    for p,idx in steps:
        if p==0:
            known[idx[0]]=guess[idx[0]];continue
        A,b=sys[p];extra=[[int(j==i) for j in range(n)] for i in sorted(known)]
        out=affine(A+extra,b+[known[i] for i in sorted(known)],n,p)
        if out is None:return None
        x,K=out
        for i in idx:
            assert all(v[i]==0 for v in K)
            if x[i] not in (0,1):return None
            known[i]=x[i];S['force_steps']+=1
    raw=[0]*a.width(a.parse(F))
    for i,z in known.items():raw[vs[i]]=z
    W=a.mark(raw)
    return W if a.verify(F,W) else None
def fixture(n,offset):
    # Actual alternating XOR and MOD3-zero four-bit local gates. They are
    # constraints on raw keys, not a promise about proof syntax or Q history.
    # Each gate adds one fresh coordinate determined by earlier ones at its
    # own modulus. Raw var names may be permuted/gapped to test codec.
    perm=list(range(n));rng.shuffle(perm);perm=[i+offset for i in perm]
    C=[((perm[0],0),(perm[0],1))];xors=mods=0
    for j in range(3,n):
        if j%2:
            ids=tuple(perm[k] for k in (j-2,j-1,j))
            C.extend(truthclauses(ids,lambda v:sum(v)%2==0));xors+=1
        else:
            ids=tuple(perm[k] for k in (j-3,j-2,j-1,j))
            C.extend(truthclauses(ids,lambda v:sum(v)%3==0));mods+=1
    F=a.encode(tuple(C));vs,sys=extract(F);assert sys is not None
    m=len(vs);assert m==n
    dim={p:len(affine(A,b,m,p)[1]) for p,(A,b) in sys.items()}
    assert dim[2]==n-xors and dim[3]==n-mods
    seeds,steps=schedule(sys,m);assert len(seeds)<=3
    if len(seeds)<min(dim.values()):
        S['crossprime_strict']+=1;S['max_single_rankgap']=max(S['max_single_rankgap'],min(dim.values())-len(seeds))
    S['seed_bits']+=len(seeds);S['fixtures']+=1;S['rawbits']+=len(F)
    # Independent actual original forward gate construction from three
    # initial bits; raw verification checks every candidate.
    expect=set()
    for first in itertools.product((0,1),repeat=3):
        w=list(first);ok=True
        for j in range(3,n):
            p=2 if j%2 else 3;k=2 if p==2 else 3
            z=-sum(w[-k:])%p
            if z not in (0,1):ok=False;break
            w.append(z)
        if ok:
            raw=[0]*a.width(a.parse(F))
            for i,b in zip(perm,w):raw[i]=b
            W=a.mark(raw);assert a.verify(F,W);expect.add(W)
    got=set()
    for b in itertools.product((0,1),repeat=len(seeds)):
        W=decode(F,vs,sys,seeds,steps,b)
        if W is None:S['rejected']+=1
        else:
            got.add(W);S['actual_val']+=1
    assert got==expect
    S['reconstructed']+=len(got)
    # Add genuinely arbitrary non-affine raw constraints on determined
    # bits; decoder remains complete by exact final raw verification.
    cl=tuple((rng.choice(perm),rng.randrange(2)) for j in range(min(5,n)))
    H=a.encode(a.parse(F)+(cl,));vv,sy=extract(H)
    if sy is not None:
        sd,st=schedule(sy,len(vv));got2={W for b in itertools.product((0,1),repeat=len(sd)) if (W:=decode(H,vv,sy,sd,st,b)) is not None}
        assert got2=={W for W in expect if a.verify(H,W)}
def valuation(x,p,e):
    if x==0:return e
    v=0
    while x%p==0:v+=1;x//=p
    return v
def saturated(H,b,p,e):
    # Exact invertible row/column diagonalization over local ring.
    q=p**e;m=len(H);n=len(H[0]);A=[list(row) for row in H];b=list(b)
    V=[[int(i==j) for j in range(n)] for i in range(n)]
    piv=[]
    for k in range(min(m,n)):
        loc=min(((valuation(A[i][j]%q,p,e),i,j) for i in range(k,m) for j in range(k,n)),default=(e,k,k))
        a0,i,j=loc
        if a0==e:break
        A[k],A[i]=A[i],A[k];b[k],b[i]=b[i],b[k]
        for R in (A,V):
            for row in R:row[k],row[j]=row[j],row[k]
        g=p**a0;unit=(A[k][k]%q)//g;u=pow(unit,-1,q)
        A[k]=[x*u%q for x in A[k]];b[k]=b[k]*u%q;assert A[k][k]==g
        for i in range(k+1,m):
            t=(A[i][k]%q)//g
            A[i]=[(x-t*y)%q for x,y in zip(A[i],A[k])];b[i]=(b[i]-t*b[k])%q
            assert A[i][k]==0
        for j in range(k+1,n):
            t=(A[k][j]%q)//g
            for R in (A,V):
                for row in R:row[j]=(row[j]-t*row[k])%q
            assert A[k][j]==0
        piv.append(g)
    assert all(A[i][j]==(piv[i] if i==j and i<len(piv) else 0) for i in range(m) for j in range(n))
    if any(b[i]%g for i,g in enumerate(piv)) or any(b[len(piv):]):return None
    y=[0]*n
    for i,g in enumerate(piv):y[i]=b[i]//g%p
    o=tuple(sum(v*t for v,t in zip(row,y))%p for row in V)
    K=[tuple(row[j]%p for row in V) for j in range(len(piv),n)]
    return o,K
for n in (6,8,12,20,32,48):fixture(n,rng.randrange(3))
for _ in range(120):
    n=rng.randrange(1,6);C=[]
    for t in range(rng.randrange(2,14)):
        vs=rng.sample(range(n),rng.randrange(1,min(4,n)+1))
        C.append(tuple((v,rng.randrange(2)) for v in vs))
    C.extend(((v,0),(v,1)) for v in range(n))
    F=a.encode(tuple(C));vv,sy=extract(F)
    expect={a.mark(w) for w in itertools.product((0,1),repeat=n) if a.verify(F,a.mark(w))}
    if sy is None:
        assert not expect;S['local_contradictions']+=1
    else:
        if any(affine(A,b,len(vv),p) is None for p,(A,b) in sy.items()):
            assert not expect;S['local_contradictions']+=1
        else:
            se,st=schedule(sy,len(vv))
            found={W for b in itertools.product((0,1),repeat=len(se)) if (W:=decode(F,vv,sy,se,st,b)) is not None}
            assert found==expect;S['arbitrary_raw_assignments']+=2**len(se)
    S['arbitrary_raw_cases']+=1
for p,e in [(2,2),(2,3),(3,2)]:
    q=p**e
    for _ in range(35):
        n=3;m=2;H=[[rng.randrange(q) for j in range(n)] for i in range(m)];b=[rng.randrange(q) for i in range(m)]
        z=saturated(H,b,p,e)
        expect={tuple(v%p for v in x) for x in itertools.product(range(q),repeat=n) if all(sum(a*c for a,c in zip(row,x))%q==r for row,r in zip(H,b))}
        got=set()
        if z:
            o,K=z
            for s in itertools.product(range(p),repeat=len(K)):got.add(tuple((v+sum(c*k[i] for c,k in zip(s,K)))%p for i,v in enumerate(o)))
        assert got==expect;S['saturation_tests']+=1
# Exact naive-reduction trap: 2x=2 (mod4) forces x mod2=1.
assert saturated([[2]],[2],2,2)==((1,),[])
print(S)
