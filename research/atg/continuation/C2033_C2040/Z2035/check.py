"""Actual guarded orbit sections, compatible quotient and leaf repair."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C2017_C2024/Z2019/check.py'
ns={'__file__':str(p),'__name__':'z2019_support'}
exec(p.read_text().rsplit('for levels in (3,6,10):',1)[0],ns)
a=ns['a'];recover=ns['recover'];leaf_target=ns['leaf_target'];shell=ns['shell']
section=ns['section'];project=ns['project'];count_words=ns['count_words'];tidy=ns['tidy']
p2=here.parents[1]/'C1953_C1960/Z1955/check.py'
nd={'__file__':str(p2),'__name__':'z1955_support'}
exec(p2.read_text().split('for _ in range(70):')[0],nd)
basis=nd['basis'];null=nd['null'];affine=nd['affine'];dot=nd['dot'];rng=random.Random(2035)
S=dict(fixtures=0,period_groups=0,orbit_action=0,quotient_profiles=0,
       quotient_exhaust=0,compat_lifts=0,canonical_lifts=0,guard_no=0,
       orbit_repairs=0,exact_repairs=0,arithmetic_no_repair=0,
       guarded_shell_checks=0,nonlinear_guard=0,guard_reduces_orbits=0,
       large_private=0,actual_forward=0,raw_chart_infer=0)
def solve(rows,rhs,n):
    z=affine([[(x>>i)&1 for i in range(n)] for x in rows],rhs,n,2)
    if z is None:return None
    o,K=z
    return sum(b<<i for i,b in enumerate(o)),tuple(sum(b<<i for i,b in enumerate(v)) for v in K)
def lin(B,z):
    y=0
    for i,v in enumerate(B):
        if z>>i&1:y^=v
    return y
def wt(x,m):return a.mark(tuple((x>>i)&1 for i in range(m)))
def idx(w,m):return sum(w[i]<<i for i in range(m))
def symmetry(F):
    C=a.parse(F);m=a.width(C);G={}
    for cl in C:
        ids=tuple(sorted({v for v,b in cl}));G.setdefault(ids,[]).append(cl)
    rows=[]
    for I,cs in G.items():
        q=len(I);assert q<=3
        D={z for z in range(1<<q) if all(any((z>>I.index(v)&1)==b for v,b in cl) for cl in cs)}
        H=basis(h for h in range(1<<q) if {z^h for z in D}==D)
        for r in null(H,q):rows.append(sum(1<<v for j,v in enumerate(I) if r>>j&1))
        S['period_groups']+=1
    H=basis(null(rows,m))
    piv={h.bit_length()-1 for h in H}
    B=tuple(1<<i for i in range(m) if i not in piv)
    assert len(B)+len(H)==m
    return H,B
def canonical(x,H):
    for h in reversed(H):
        if x>>(h.bit_length()-1)&1:x^=h
    return x
def rephase(F,H,c,A,b):
    m=a.width(a.parse(F));assert c==canonical(c,H) and a.verify(F,wt(c,m))
    M=[sum(dot(r,h)<<j for j,h in enumerate(H)) for r in A]
    z=solve(M,[rhs^dot(r,c) for r,rhs in zip(A,b)],len(H))
    if z is None:S['guard_no']+=1;return None
    x=c^lin(H,z[0]);assert canonical(x,H)==c
    assert a.verify(F,wt(x,m)) and all(dot(r,x)==rhs for r,rhs in zip(A,b))
    S['compat_lifts']+=1;return x
def gatecl(ids,ok):
    return tuple(tuple((v,1-((x>>j)&1)) for j,v in enumerate(ids))
                 for x in range(1<<len(ids)) if not ok(tuple((x>>j)&1 for j in range(len(ids)))))
def make_quotient(F,H,B,A,b):
    m=a.width(a.parse(F));k=len(B);mp={v.bit_length()-1:i for i,v in enumerate(B)}
    C=[];n=k;gates=[]
    # Pivot coordinates are zero in canonical representatives.
    for cl in a.parse(F):
        if any(v not in mp and s==0 for v,s in cl):continue
        C.append(tuple((mp[v],s) for v,s in cl if v in mp))
    # Left annihilator of AH gives exactly solvable rephasing condition.
    AHcols=[sum(dot(r,h)<<i for i,r in enumerate(A)) for h in H]
    L=null(AHcols,len(A));ABrows=[sum(dot(r,u)<<j for j,u in enumerate(B)) for r in A]
    eqs=[]
    for ell in L:
        row=lin(ABrows,ell);rhs=dot(ell,sum(v<<i for i,v in enumerate(b)));eqs.append((row,rhs))
        js=[j for j in range(k) if row>>j&1]
        if not js:
            if rhs:C.append(())
            continue
        v=js[0]
        for j in js[1:]:
            z=n;n+=1;C.extend(gatecl((v,j,z),lambda xs:xs[2]==(xs[0]^xs[1])))
            gates.append((z,v,j));v=z
        C.append(((v,rhs),))
    C.extend(((j,0),(j,1)) for j in range(k))
    Q=a.encode(tuple(C))
    assert a.width(a.parse(Q))==n
    def encode(z):
        w=[(z>>j)&1 for j in range(k)]+[0]*(n-k)
        for t,x,y in gates:w[t]=w[x]^w[y]
        return a.mark(w)
    def lift(w):
        assert a.verify(Q,w);c=lin(B,idx(w,k));x=rephase(F,H,c,A,b)
        assert x is not None;S['canonical_lifts']+=1;return x
    def forward(z):
        assert a.verify(F,wt(z,m)) and all(dot(r,z)==rhs for r,rhs in zip(A,b))
        c=canonical(z,H);w=encode(sum(dot(c,u)<<j for j,u in enumerate(B)))
        assert a.verify(Q,w);S['actual_forward']+=1;return w
    return Q,encode,lift,forward,eqs
for _ in range(75):
    m=rng.randrange(1,7);C=[]
    for j in range(rng.randrange(1,7)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(m),rng.randrange(1,min(m,3)+1))))
    C.extend(((j,0),(j,1)) for j in range(m));F=a.encode(tuple(C))
    H,B=symmetry(F);W=count_words(F);Wset=set(W)
    for x in W:
        for t in range(1<<len(H)):
            y=x^lin(H,t);assert y in Wset and canonical(y,H)==canonical(x,H);S['orbit_action']+=1
    A=tuple(rng.randrange(1<<m) for _ in range(rng.randrange(1,4)));b=tuple(rng.randrange(2) for _ in A)
    good={x for x in W if all(dot(r,x)==v for r,v in zip(A,b))}
    want={canonical(x,H) for x in good}
    for c in {canonical(x,H) for x in W}:
        x=rephase(F,H,c,A,b);assert (x is not None)==(c in want)
    Q,encode,lift,forward,eqs=make_quotient(F,H,B,A,b);got=set()
    for z in range(1<<len(B)):
        w=encode(z);c=lin(B,z)
        if a.verify(Q,w):
            got.add(c);assert lift(w) in good;S['quotient_profiles']+=1
        else:assert c not in want
    for x in good:assert a.verify(Q,forward(x))
    assert got==want
    # Independent full auxiliary-word exhaustive count on small Q.
    if a.width(a.parse(Q))<=10:
        assert len(count_words(Q))==len(want);S['quotient_exhaust']+=1
    S['fixtures']+=1
# Nonlinear leaf relation with three distinct symmetry orbits.
# z OR (x XOR y), forbidding 000 and 110. Guard x+y=0,z=1 leaves one.
F=a.encode((((0,1),(1,1),(2,1)),((0,0),(1,0),(2,1))))
H,B=symmetry(F);assert len(H)==1
Q,enc,lift,fw,eq=make_quotient(F,H,B,(3,4),(0,1))
assert len(count_words(Q))==1 and len({canonical(x,H) for x in count_words(F)})==3
w=recover(Q,1);assert w is not None and a.verify(F,wt(lift(w),3));S['guard_reduces_orbits']+=1
# Large actual leaf: one fixed triangular permutation root, many
# independent paired parity slack fields -> 2^k genuine leaf witnesses,
# one canonical orbit. Guard units select arbitrary slack assignments.
core=leaf_target(3);cm=a.width(a.parse(core));k=12
C=list(a.parse(core))
for j in range(k):
    x=cm+2*j;y=x+1
    C.extend((((x,0),(y,1)),((x,1),(y,0))))
G=a.encode(tuple(C));m=a.width(a.parse(G));H,B=symmetry(G)
assert len(H)==k
cw=count_words(core)[0] # all slack bits zero
assert a.verify(G,wt(cw,m)) and canonical(cw,H)==cw
for j in (0,k-1):assert a.verify(G,wt(cw^(3<<(cm+2*j)),m))
S['large_private']+=1
def guard_parent(code):
    A=tuple(1<<(cm+2*j) for j in range(4));b=tuple((code>>j)&1 for j in range(4))
    base=a.encode(tidy(list(a.parse(G))+[((r.bit_length()-1,v),) for r,v in zip(A,b)]))
    d=shell(base,code&1,1);S['guarded_shell_checks']+=1
    return d,A,b
def infer_guard_chart(F):
    # Infer actual guard code from exact literal syntax, with the checked
    # DP shell certificate for each public possible guard.
    for code in range(16):
        d,A,b=guard_parent(code)
        if d[0]==F:
            S['raw_chart_infer']+=1;return d,A,b
    return None
def compatible_section(d,A,b,c):
    x=rephase(G,H,c,A,b)
    if x is None:return None
    z=wt(x,m);assert a.verify(d[5],z)
    u=section(d,z);assert a.verify(d[0],u);return u
# Fixed-table naive exact witnesses vs arithmetic orbit reps. New guards
# depend on filled payload; native chart on actual F recovers same guard.
def run(use_orbit,arith=False):
    slots=[];fails=0
    for t in range(5):
        code=len(slots);d,A,b=guard_parent(code);F=d[0]
        # Actual source challenge from known orbit by verified guard solver.
        x=rephase(G,H,cw,A,b);assert x is not None
        w=section(d,wt(x,m),fill=1);assert a.verify(F,w)
        # Native chart compiled from F alone, no source challenge metadata.
        actual=infer_guard_chart(F);assert actual is not None
        d,A,b=actual
        # True forward projection removes checked private shell.
        v=project(d,w);assert a.verify(G,v);x0=idx(v,m);assert all(dot(r,x0)==q for r,q in zip(A,b))
        yes=None
        for x1 in slots:
            if use_orbit:yes=compatible_section(d,A,b,x1)
            elif all(dot(r,x1)==q for r,q in zip(A,b)):yes=section(d,wt(x1,m))
            if yes is not None:break
        if arith and yes is None:
            Q,enc,lift,fw,eq=make_quotient(G,H,B,A,b)
            q=recover(Q,1)
            if q is not None:yes=section(d,wt(lift(q),m))
        if yes is not None:
            assert a.verify(F,yes);return fails
        fails+=1
        t0=canonical(x0,H) if use_orbit else x0
        assert t0 not in slots;slots.append(t0)
    return fails
assert run(False)==5;S['exact_repairs']=5
assert run(True)==1;S['orbit_repairs']=1
assert run(True,True)==0;S['arithmetic_no_repair']=1
# Nonlinear guard on a full free orbit is arbitrary raw SAT, not an affine
# compatibility problem. Concrete impossible guard despite root orbit nonempty.
G=a.encode(tuple(((j,0),(j,1)) for j in range(6)))
H,B=symmetry(G);assert len(H)==6 and not B
C=[((2*i,1),(2*i+1,1)) for i in range(3)]
C.extend(((2*i+h,0),(2*j+h,0)) for i,j in itertools.combinations(range(3),2) for h in (0,1))
F=a.encode(tuple(C))
assert count_words(G) and not count_words(F);S['nonlinear_guard']+=1
print(S)
