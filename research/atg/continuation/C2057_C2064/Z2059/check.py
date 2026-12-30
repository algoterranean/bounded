"""Actual 3-round semantic palette from first-witness affine image."""
from pathlib import Path
import itertools
here=Path(__file__).resolve().parent
p=here.parents[1]/'C2049_C2056/Z2051/check.py'
ns={'__file__':str(p),'__name__':'z2051_support'}
exec(p.read_text().split('# Actual nonlinear leaf allows')[0],ns)
a=ns['a'];symmetry=ns['symmetry'];make_quotient=ns['make_quotient']
solve=ns['solve'];basis=ns['basis'];dot=ns['dot'];lin=ns['lin'];canonical=ns['canonical']
wt=ns['wt'];count_words=ns['count_words'];shell=ns['shell'];section=ns['section']
project=ns['project'];tidy=ns['tidy'];parity_cl=ns['parity_cl'];env_key=ns['env_key']
G=a.encode((((0,1),(1,1)),((0,1),(2,1)),((3,0),(4,1)),((3,1),(4,0))))
H,B=symmetry(G);assert H==(24,) # free translation of slack pair
# First raw has x0=x1, plus four actual unconstrained payload bits.
C=list(parity_cl(3,0,6));C.extend(((j,0),(j,1)) for j in range(6))
F1=a.encode(tuple(C));first_words=count_words(F1);assert len(first_words)==32
# Genuine affine envelope extracted from exact actual local parity group:
# use Z1955 real group extractor and affine parameterization.
q=here.parents[1]/'C1953_C1960/Z1955/check.py'
nd={'__file__':str(q),'__name__':'z1955_support'}
exec(q.read_text().split('for _ in range(70):')[0],nd)
make=nd['make'];null=nd['null'];vs,o,K,k,raw,forms=make(F1)
assert vs==list(range(6)) or tuple(vs)==tuple(range(6))
org=sum(b<<i for i,b in enumerate(o));V=tuple(sum(b<<i for i,b in enumerate(v)) for v in K)
# Second semantic guard A on G: root x,y and slack a; RHS uses
# first witness x0,x1 and parity of ALL first witness bits.
A=(1,2,8);P=(1,2,63)
AHcols=[sum(dot(r,h)<<i for i,r in enumerate(A)) for h in H]
L=null(AHcols,len(A))
ABrows=[sum(dot(r,u)<<j for j,u in enumerate(B)) for r in A]
R=tuple(lin(ABrows,l) for l in L) # canonical envelope row coefficients
LP=tuple(lin(P,l) for l in L) # effective RHS observable on prior witness
def profile(w):return sum(dot(l,w)<<i for i,l in enumerate(LP))
p0=profile(org);PV=basis(profile(v) for v in V)
assert len(PV)==1
labels=sorted({p0^lin(PV,i) for i in range(1<<len(PV))})
assert labels==sorted({profile(w) for w in first_words})
S=dict(first_witnesses=len(first_words),effective_rank=len(PV),raw_guard_rank=0,
       palette=0,chart_keys=0,source_coverage=0,palette_sat_checks=0,
       distinct_f2_raw=0,quotient_cases=0,second_opposite_sign=0,
       ideal_dialogues=0,all_palette_good=0,passing_dialogues=0,
       final_unvisited_palette=0,final_fallback=0,stale_wrong=0,
       proof_shell_checks=0,actual_lifts=0)
def raw_b(w):return tuple(dot(p,w) for p in P)
def eff_b(b):
    z=sum(x<<i for i,x in enumerate(b));return tuple(dot(l,z) for l in L)
# Check raw RHS variation is larger than semantically effective image.
raw_img=basis(sum(dot(p,v)<<i for i,p in enumerate(P)) for v in V)
S['raw_guard_rank']=len(raw_img);assert len(raw_img)==2
palette={}
for label in labels:
    rhs=tuple((label>>j)&1 for j in range(len(L)))
    E=env_key(tuple(zip(R,rhs)),len(B));assert E is not None
    # Build actual quotient via a PUBLIC affine-envelope representative,
    # not a genuine first satisfying witness. No SAT needed to choose it.
    rows=[sum(dot(l,v)<<j for j,v in enumerate(V)) for l in LP]
    z=solve(rows,[(label>>i&1)^(p0>>i&1) for i in range(len(LP))],len(V))
    assert z is not None
    w=org^lin(V,z[0]);b=raw_b(w)
    Q,enc,lift,fw,eqs=make_quotient(G,H,B,A,b)
    assert env_key(eqs,len(B))==E
    good=[]
    for c in range(1<<len(B)):
        z=enc(c)
        if a.verify(Q,z):good.append(lift(z))
    palette[E]=(Q,bool(good),label)
    S['palette_sat_checks']+=1
assert len(palette)==2 and {p[1] for p in palette.values()}=={False,True}
S['palette']=len(palette);S['second_opposite_sign']+=1
# Actual second-query chart source: full first witness affects all parity
# slack guards and private proof shell details, yet exact E palette above.
charts={}
for b in itertools.product((0,1),repeat=3):
    C=list(a.parse(G))
    for r,v in zip(A,b):C.extend(parity_cl(r,v,5))
    base=a.encode(tidy(C));Q,enc,lift,fw,eqs=make_quotient(G,H,B,A,b)
    E=env_key(eqs,len(B))
    good=[lift(enc(c)) for c in range(1<<len(B)) if a.verify(Q,enc(c))]
    S['quotient_cases']+=1
    if E in palette:assert bool(good)==palette[E][1]
    for tag in (0,1):
        for extra in (1,2,3):
            d=shell(base,tag,extra);F=d[0];charts[F]=(d,E,good,b)
            S['proof_shell_checks']+=1;S['chart_keys']+=1
def choose(b,tag,extra):
    return next(F for F,(d,E,g,p) in charts.items() if p==b and d[3]==tag and len(d[2])==extra)
def idx(w,m):return sum(w[i]<<i for i in range(m))
def second(w,pub):
    b=raw_b(w);return choose(b,(w.bit_count()+sum(pub))%2,1+(w.bit_count()%2))
for w in first_words:
    for pub in ((0,0),(1,1)):
        F=second(w,pub);d,E,good,b=charts[F]
        assert E==env_key(tuple(zip(R,eff_b(b))),len(B))
        assert E in palette;S['source_coverage']+=1
S['distinct_f2_raw']=len({second(w,pub) for w in first_words for pub in ((0,0),(1,1))})
# Actual native semantic classifier: F1 first raw sign; for other F
# compute public exact chart key from literal guarded shell, choose
# palette seed, otherwise fallback. Chart data never inspected w1.
order=sorted(palette,key=lambda E:palette[E][2])
def color(F):
    if F==F1:return 0
    if F in charts:
        E=charts[F][1]
        if E in palette:return 1+order.index(E)
    return 3
def truth(F):
    if F==F1:return True
    if F in charts:return bool(charts[F][2])
    return bool(count_words(F))
def witness(F,pub):
    if F==F1:
        # Genuine deterministic choice from first SAT query; external
        # SAT-oracle policy may depend on public seed bits.
        return wt(next(w for w in first_words if (w&1)==pub[0]),6)
    if F in charts:
        d,E,good,b=charts[F];w=section(d,wt(good[0],5));assert a.verify(F,w);S['actual_lifts']+=1;return w
    return wt(count_words(F)[0],a.width(a.parse(F)))
def third(w1,w2,pub,F2):
    # Unrestricted full prior separate witness dependence; sometimes
    # deliberately query OTHER palette key, never visited at round 2.
    if pub[1]==0:
        d,E,g,b=charts[F2];v=(b[0]^1,b[1]^1,(sum(w1)+sum(w2))%2)
        return choose(v,(sum(w1)+sum(w2)+pub[0])%2,3)
    bit=(sum(w1)+sum(w2)+pub[0])%2
    return a.encode((((0,1),),)) if bit else a.encode((((0,1),),((0,0),)))
for pub in itertools.product((0,1),repeat=2):
    for signs in itertools.product((0,1),repeat=4):
        S['ideal_dialogues']+=1
        if not signs[0]:continue
        w1=witness(F1,pub);assert a.verify(F1,w1)
        F2=second(idx(w1,6),pub);c2=color(F2)
        if bool(signs[c2])!=truth(F2):continue
        w2=witness(F2,pub) if signs[c2] else ()
        F3=third(w1,w2,pub,F2);c3=color(F3)
        if c3!=3:
            assert c3!=c2 and F3!=F2
            S['final_unvisited_palette']+=1
            if bool(signs[c3])!=truth(F3):S['stale_wrong']+=1
        else:S['final_fallback']+=1
        good_palette=all(bool(signs[1+j])==palette[E][1] for j,E in enumerate(order))
        if good_palette:S['all_palette_good']+=1
        if bool(signs[c3])!=truth(F3):continue
        if signs[c3]:assert a.verify(F3,witness(F3,pub))
        S['passing_dialogues']+=1
assert S['stale_wrong']>0 and S['all_palette_good']>0 and S['passing_dialogues']>0
print(S)
