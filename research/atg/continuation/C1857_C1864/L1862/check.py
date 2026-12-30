from pathlib import Path
import random,itertools,importlib.util,sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
spec=importlib.util.spec_from_file_location('proofkeys1862',p);P=importlib.util.module_from_spec(spec);sys.modules[spec.name]=P;spec.loader.exec_module(P)
rng=random.Random(1862);product=itertools.product

def reach(E,n):
    out=[{i} for i in range(n)]
    for a,b in E:out[a].add(b)
    for k in range(n):
        for i in range(n):
            if k in out[i]:out[i]|=out[k]
    return out

def subsets(xs):
    xs=list(xs)
    for bits in product((0,1),repeat=len(xs)):yield {x for x,b in zip(xs,bits) if b}

# Exact abstract optimization; C is monotone DNF on original leaf occurrences.
checks=0;cmp=0;strict=0
for t in range(240):
    n=rng.randrange(3,9);o=rng.randrange(1,n);O=set(range(o));E={(i,j) for i in range(n) for j in range(n) if rng.random()<.17};R=reach(E,n)
    pos=set().union(*(R[i] for i in range(n) if rng.random()<.15));un=set(range(n))-pos
    M=[set(rng.sample(list(O),rng.randrange(1,o+1))) for _ in range(rng.randrange(1,6))]
    C=lambda A:any(m<=A for m in M)
    if C(pos&O):continue
    h=[rng.randrange(1,15) for _ in range(n)]
    good=lambda D:not C({i for i in O if not (R[i]&D)})
    vals=[max((h[i] for i in D),default=0) for D in subsets(un) if good(D)]
    assert vals
    best=min(vals)
    got=next(t for t in sorted({0,*h}) if good({i for i in un if h[i]<=t}))
    assert got==best;checks+=1
    literal=min(max((h[i] for i in D),default=0) for D in subsets(O-pos) if not C(O-D))
    strict+=best<literal
    D={i for i in un if h[i]<=got}
    assert all(any(R[i]&D for i in m) for m in M);cmp+=len(M)
print(f'{checks} exhaustive unary bottleneck optima ({strict} strictly improve literal-only cuts), {cmp} genuine cut-mask intersections')

# Concrete overlapping raw F: cyclic shared Boolean boundary, private original rows
# require two separately checked shared predicates; row-to-atom projection unary,
# two witnessed atoms combine to genuine selected row witness.
sk=Ed25519PrivateKey.generate();pk=sk.public_key()

def H(n):
    bits=[rng.randrange(2) for _ in range(n)];g=bits[0]^bits[1]
    cs=[((0,1-x),(1,1-y),(n,x^y)) for x,y in product((0,1),repeat=2)]
    cs += [((n,g),)]+[((j,bits[j]),) for j in range(2,n) if rng.randrange(2)]
    f=P.encode(tuple(cs));w=tuple(bits+[g]);assert P.verify(f,P.mark(w));return f,w

def exact_cycle(pairs,available,pins,field,m):
    # actual compatible-row DP; retain initial b0 to enforce final wrap
    def ok(i,u,v):
        if (u,v) not in pairs[i] or (i,u,v) not in available:return False
        if i in pins and pins[i]!=u:return False
        if (i+1)%m in pins and pins[(i+1)%m]!=v:return False
        if m+i in pins and pins[m+i]!=field(i,u,v):return False
        return True
    for start in (0,1):
        if 0 in pins and pins[0]!=start:continue
        live={start}
        for i in range(m):live={v for u in live for v in (0,1) if ok(i,u,v)}
        if start in live:return True
    return False

def lex_q(pairs,available,field,m):
    if not exact_cycle(pairs,available,{},field,m):return None
    pins={}
    for j in range(2*m):
        pins[j]=0
        if not exact_cycle(pairs,available,pins,field,m):pins[j]=1
    assert exact_cycle(pairs,available,pins,field,m)
    return tuple(pins[j] for j in range(2*m))

fixtures=promos=livepromos=diagnostic=signs=rawbits=profiles=dpchecks=projections=0
for trial in range(60):
    m=rng.randrange(3,8);n=rng.randrange(3,7);width=n+1
    atoms={(i,b):H(n) for i in range(m) for b in (0,1)}
    guaranteed=tuple(rng.randrange(2) for i in range(m));pairs=[];rows={};witnesses={}
    for i in range(m):
        j=(i+1)%m;ps={(guaranteed[i],guaranteed[j])}|{r for r in product((0,1),repeat=2) if rng.random()<.7};pairs.append(tuple(sorted(ps)))
        for a,b in ps:
            k=(i,a,b);left,lw=atoms[i,a];right,rw=atoms[j,b]
            G=P.encode(P.parse(left)+tuple(tuple((u+width,v) for u,v in c) for c in P.parse(right)))
            rows[k]=G;witnesses[k]=lw+rw;assert P.verify(G,P.mark(witnesses[k]))
    Fcs=[];x=m;selector={};private={}
    for i in range(m):
        ps=pairs[i];ss=list(range(x,x+len(ps)));x+=len(ps);pr=list(range(x,x+2*width));x+=2*width;private[i]=pr
        Fcs.append(tuple((s,1) for s in ss));Fcs.extend(((a,0),(b,0)) for a,b in itertools.combinations(ss,2))
        for (a,b),t in zip(ps,ss):
            k=(i,a,b);selector[k]=t
            Fcs.extend((((t,0),(i,a)),((t,0),((i+1)%m,b))))
            Fcs.extend(((t,0),)+tuple((pr[u],v) for u,v in c) for c in P.parse(rows[k]))
    F=P.encode(tuple(Fcs));rawbits+=len(F)
    def lift(b,W):
        out=[0]*x;out[:m]=list(b)
        for i in range(m):
            k=(i,b[i],b[(i+1)%m]);out[selector[k]]=1
            w=W[k];assert P.verify(rows[k],P.mark(w))
            for j,z in zip(private[i],w):out[j]=z
        assert P.verify(F,P.mark(tuple(out)));return out
    possible=[b for b in product((0,1),repeat=m) if all((b[i],b[(i+1)%m]) in pairs[i] for i in range(m))]
    assert possible;Pknown={};knownrows={};seen=[];previous=None
    def f(i,a,b):return knownrows[i,a,b][0]^knownrows[i,a,b][width]
    while True:
        # Forward rule only uses actual attained witnesses; retain first canonical row values.
        for k in rows:
            i,a,b=k;prereq=((i,a),((i+1)%m,b))
            if k not in knownrows and all(q in Pknown for q in prereq):
                knownrows[k]=Pknown[prereq[0]]+Pknown[prereq[1]];assert P.verify(rows[k],P.mark(knownrows[k]))
        q=lex_q(pairs,knownrows,f,m)
        actual=[b+tuple(f(i,b[i],b[(i+1)%m]) for i in range(m)) for b in possible if all((i,b[i],b[(i+1)%m]) in knownrows for i in range(m))]
        assert q==(min(actual) if actual else None);dpchecks+=1
        if q is not None:
            actualW=lift(q[:m],knownrows);seen.append(q)
            assert previous is None or q<=previous;previous=q
        # Continue past first positive to test monotonicity of real observed profile set.
        missing=set(atoms)-set(Pknown)
        if not missing:break
        unseen_possible=[b for b in possible if any((i,b[i]) in missing for i in range(m))]
        if not unseen_possible:break
        # When no current positive, the shared cut blocks ALL possible original-row joins.
        if q is None:
            assert all(any((i,b[i]) in missing for i in range(m)) for b in possible)
        # Sign actual shared predicates (only the unknown ones), project exposed actual global witness.
        signed={}
        for k in missing:
            G,_=atoms[k];msg=bytes(G)+rng.randbytes(24);sig=sk.sign(msg);pk.verify(sig,msg);signed[k]=(msg,sig);signs+=1
        b=rng.choice(unseen_possible);W=lift(b,witnesses)
        v=next((i,b[i]) for i in range(m) if (i,b[i]) in signed)
        i,bit=v;k=(i,b[i],b[(i+1)%m]);assert W[selector[k]]==1
        w=tuple(W[j] for j in private[i]);assert P.verify(rows[k],P.mark(w))
        hm=w[:width];assert P.verify(atoms[v][0],P.mark(hm));pk.verify(signed[v][1],signed[v][0]);projections+=1
        # Retained root actual normalized inputs, reconstruct XOR extension.
        keep=hm[:n];real=keep+(keep[0]^keep[1],);assert P.verify(atoms[v][0],P.mark(real))
        Pknown[v]=real;promos+=1
        if q is None:livepromos+=1
        else:diagnostic+=1
        del W,w,hm,signed,keep
        assert len(Pknown)<=len(atoms)
    assert seen and len(set(seen))<=len(Pknown)+1
    profiles+=len(set(seen));fixtures+=1
print(f'{fixtures} actual overlapping shared prerequisite fixtures, {promos} genuine projected root additions ({livepromos} negative-cut exposures, {diagnostic} post-positive diagnostic additions), {projections} raw transport checks, {signs} real token checks, {rawbits} raw bits, {dpchecks} actual lex projected DP checks, {profiles} canonical observed profiles')

# Missing-known-positive is not an immutable negative: sole compatible row becomes available.
assert lex_q([[(0,0)]]*3,{},lambda *a:0,3) is None
only={(i,0,0) for i in range(3)}
assert lex_q([[(0,0)]]*3,only,lambda *a:0,3)==(0,)*6

# Exact arbitrary hyperedge closure-avoidance NP-hardness reduction: tiny 3CNFs.
red=assign=0
for trial in range(120):
    n=rng.randrange(1,6);Hcs=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(3)) for j in range(rng.randrange(1,10))]
    sat=any(all(any(x[j]==b for j,b in c) for c in Hcs) for x in product((0,1),repeat=n))
    rules=[{2*i,2*i+1} for i in range(n)] + [{2*j+(1-b) for j,b in c} for c in Hcs]
    found=False
    for M in subsets(range(2*n)):
        if not all(2*i in M or 2*i+1 in M for i in range(n)):continue
        if not any(R<=M for R in rules):found=True
        assign+=1
    assert found==sat;red+=1
print(f'{red} exact hyperedge negative-closure reductions / {assign} selected mask checks; temporary-unavailability deletion control passed')
