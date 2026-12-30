"""Actual gate inversion CNF, affine isolation, bounded-degree local witness extraction."""
from pathlib import Path
import itertools,random,collections,contextlib,io
from fractions import Fraction
base=Path(__file__).resolve().parents[2]
p=base/'C2953_C2960/R2953/frontier.py';ns={'__file__':str(p)}
with contextlib.redirect_stdout(io.StringIO()):
    exec(p.read_text().split('total=[0]*7')[0],ns)
menu,horn=ns['menu'],ns['horn']
p=base/'C2929_C2936/G2932/controls.py';ctx={'__file__':str(p)}
exec(p.read_text().split('# Two-copy actual source relation')[0],ctx)
N,Q,packet,legal=(ctx[k] for k in ('N','Q','packet','legal'))
ctx['code'],ctx['parsed']=ctx['literal_code']((0,0))
def bits(n):return list(itertools.product((False,True),repeat=n))
def hashval(A,b,x):return tuple(bool(sum(a*t for a,t in zip(row,x))%2)^v for row,v in zip(A,b))
# Exhaust small affine family: pairwise independence and VV isolation mass
# for all nonempty subsets of the 2-bit seed cube.
xs=bits(2);mass=[Fraction(0) for _ in range(1,16)]
checks=0
for k in range(1,4):
    fam=[]
    for a in bits(2*k):
        A=[a[2*j:2*j+2] for j in range(k)]
        for b in bits(k):fam.append(tuple(hashval(A,b,x) for x in xs))
    for i,j in itertools.combinations(range(4),2):
        freq=collections.Counter((h[i],h[j]) for h in fam)
        assert len(freq)==2**(2*k) and len(set(freq.values()))==1;checks+=len(freq)
    for mask in range(1,16):
        good=sum(sum(not any(h[i]) for i in range(4) if mask>>i&1)==1 for h in fam)
        mass[mask-1]+=Fraction(good,3*len(fam))
assert min(mass)>=Fraction(1,8*3)
print('affine pairwise output cells',checks,'all subset isolation masses',len(mass),'minimum',min(mass))
# Actual noninjective toy f on 3 bits; not a cryptographic test.
def f(x):return (x[0] and x[1], x[1]^x[2])
def build(y,A,b):
    n=3;gates=[];rows=[[(0,True),(0,False)]]
    def gate(I,fun):
        nonlocal n
        j=n;n+=1
        for v in bits(len(I)):
            rows.append([(i,not a) for i,a in zip(I,v)]+[(j,fun(*v))])
        gates.append((j,tuple(I),fun))
        return j
    u=gate((0,1),lambda a,b:a and b);v=gate((1,2),lambda a,b:a^b)
    rows.extend([[(u,y[0])],[(v,y[1])]])
    for row,rhs in zip(A,b):
        I=[i for i,a in enumerate(row) if a]
        if not I:
            if rhs:rows.append([])
        else:
            z=I[0]
            for i in I[1:]:z=gate((z,i),lambda a,b:a^b)
            rows.append([(z,rhs)])
    rows.append([(n-1,True),(n-1,False)])
    def lift(x):
        z=list(x)
        for j,I,g in gates:
            assert len(z)==j;z.append(g(*(z[i] for i in I)))
        return tuple(z)
    return rows,n,lift
rng=random.Random(2972);cnt=collections.Counter()
for _ in range(120):
    x=tuple(rng.choice((False,True)) for _ in range(3));y=f(x)
    k=rng.randrange(1,5)
    A=[tuple(rng.choice((False,True)) for _ in range(3)) for _ in range(k)]
    b=tuple(rng.choice((False,True)) for _ in range(k))
    F,n,lift=build(y,A,b);raw=N.encode_formula(F)
    good=[]
    for u in bits(3):
        w=lift(u);want=f(u)==y and not any(hashval(A,b,u))
        assert N.raw_verify(raw,w)==want
        cnt['gate_Val']+=1
        if want:good.append(w)
    cnt['samples']+=1
    if len(good)!=1:continue
    cnt['isolated']+=1
    # Full variable projection, hence trivial residual Horn completion;
    # deterministic gate rows guarantee a unique full assignment.
    try:P,rows,tests,prunes=menu(F,list(range(n)),{},1,3)
    except AssertionError as e:
        assert str(e)=='degree cap unavailable'
        cnt['local_abort']+=1;continue
    assert len(P)==1
    w=horn(F,P[0],n);assert w is not None and tuple(w)==good[0]
    assert N.raw_verify(raw,w) and f(w[:3])==y
    rec=packet(raw,w);assert rec.yes and legal(raw,rec,())
    # Actual first-NO then YES-on-equivalent-key and authentic repeat.
    # Entire public y and hash in unreachable code rows, no hidden seed.
    payload=tuple(y)+tuple(bit for row in A for bit in row)+tuple(b)
    ctx['code'],ctx['parsed']=ctx['literal_code'](payload)
    assert ctx['payload'](ctx['parsed'])==payload
    negative=N.encode_formula([[(0,False),(0,True)]]+F[1:])
    no=packet(negative);yes=packet(raw,w)
    assert not no.yes and yes.yes and legal(negative,no,()) and legal(raw,yes,())
    transferred=tuple(Q.unmark(yes.assignment))
    assert N.raw_verify(negative,transferred) and not legal(negative,no,transferred)
    cnt['local_source_repeats']+=1
    cnt['actual_Q']+=3;cnt['PC_rows']+=rows;cnt['PC_tests']+=tests;cnt['PC_prunes']+=prunes
    ctx['code'],ctx['parsed']=ctx['literal_code']((0,0))
print(dict(cnt))
