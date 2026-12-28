from itertools import product
from collections import Counter
from fractions import Fraction

# Toy, explicitly NONcryptographic source: G(s)=4s has 4 seeds and 16
# outputs. Public tests use high bits only. The selected mode is shared
# across all mixed distributions; low bits can choose outside-range.
n,m=2,3
gen=lambda s:4*s
rng=set(map(gen,range(4)))
words=list(product(range(16),repeat=m))
def pattern(w):return tuple(v//4 for v in w)
base=Counter(pattern(w) for w in words)
assert len(base)==4**m
mode=max(base,key=base.get)
patterns=0
for bits in product((0,1),repeat=m):
    S={i for i,b in enumerate(bits) if b}
    # exact distribution of public mode under known toy range plant
    choices=[list(rng) if i in S else list(range(16)) for i in range(m)]
    mix=Counter(pattern(w) for w in product(*choices))
    assert all(Fraction(v,sum(mix.values()))==Fraction(base[x],sum(base.values())) for x,v in mix.items())
    # actual witness presence/absence can be independently selected
    w=tuple(gen(mode[i]) if i in S else gen(mode[i])+1 for i in range(m))
    assert pattern(w)==mode
    assert set(i for i,v in enumerate(w) if v in rng)==S
    patterns+=1

# Uniform adaptive single-target event costs exactly 1/m for any
# deterministic selector, even when T reads all raw coordinates.
adaptive=0
for h in range(9):
    T=lambda w:(sum((i+1)*x for i,x in enumerate(w))+h)%m
    counts=Counter()
    for w in words:
        for j in range(m):
            if j==T(w):
                counts[pattern(w)]+=1
    assert counts==base
    adaptive+=1

# Ordered distinct k-tuple selector event: base joint counting.
tuples=0
for k in (1,2,3):
    inds=[t for t in product(range(m),repeat=k) if len(set(t))==k]
    T=lambda w:inds[sum(w)%len(inds)]
    count=Counter()
    for w in words:
        for js in inds:
            if js==T(w):count[pattern(w)]+=1
    assert count==base
    tuples+=1

# Finite monotone witness expressions and actual tagged witness transport
# at the combinatorial syntax level (not a native CNF compiler replay).
def evalf(f,a):
    kind=f[0]
    if kind=='a':return bool(a[f[1]])
    if kind=='true':return True
    if kind=='false':return False
    if kind=='and':return evalf(f[1],a) and evalf(f[2],a)
    return evalf(f[1],a) or evalf(f[2],a)
def make(f,ws):
    kind=f[0]
    if kind=='a':return ws[f[1]]
    if kind=='true':return 'tt'
    if kind=='false':raise ValueError
    if kind=='and':return ('and',make(f[1],ws),make(f[2],ws))
    a=[i in ws for i in range(4)]
    k=1 if evalf(f[1],a) else 2
    return ('or',k,make(f[k],ws))
def extract(f,w):
    kind=f[0]
    if kind=='a':
        assert w==('w',f[1]);return {f[1]:w}
    if kind=='true':assert w=='tt';return {}
    if kind=='and':
        assert w[0]=='and';return extract(f[1],w[1])|extract(f[2],w[2])
    if kind=='or':
        assert w[0]=='or' and w[1] in (1,2);return extract(f[w[1]],w[2])
    raise AssertionError

# Build the free bounded distributive lattice on three truth variables
# by exact closure on truth tables.
V=list(product((False,True),repeat=3))
def table(f):return tuple(evalf(f,x) for x in V)
exprs={table(f):f for f in [('a',i) for i in range(3)]+[('true',),('false',)]}
while True:
    old=len(exprs)
    vals=list(exprs.values())
    for f,g in product(vals,repeat=2):
        for op in ('and','or'):
            h=(op,f,g);exprs.setdefault(table(h),h)
    if len(exprs)==old:break
assert len(exprs)==20
trans=counter=split=0
for f,g in product(exprs.values(),repeat=2):
    entails=all(not evalf(g,a) or evalf(f,a) for a in V)
    if entails:
        for a in V:
            if not evalf(g,a):continue
            ws={i:('w',i) for i,yes in enumerate(a) if yes}
            gw=make(g,ws)
            avail=extract(g,gw)
            # Truth of G certified by extracted subset, hence F under
            # tautological implication, no search for extra generator.
            fw=make(f,avail)
            assert set(extract(f,fw))<=set(avail)
            trans+=1
    else:
        assert any(evalf(g,a) and not evalf(f,a) for a in V)
        counter+=1
for f in exprs.values():
    if evalf(f,(False,False,False,False)):continue
    h=('or',f,('a',3));a=(False,False,False,True)
    assert not evalf(f,a) and evalf(h,a)
    assert not evalf(h,(False,False,False,False))
    assert not evalf(f,a) and extract(h,make(h,{3:('w',3)}))=={3:('w',3)}
    split+=1
print(f"PASS {patterns} toy shared patterns; {adaptive} adaptive selector event controls; {tuples} tuple-event controls; {len(exprs)} monotone truth tables; {trans} tagged expression transports; {counter} counterassignment controls; {split} fresh proper split controls")
