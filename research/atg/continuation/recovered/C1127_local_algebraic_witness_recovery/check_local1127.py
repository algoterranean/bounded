"""Finite exact grammar, verified self-reduction, and sparse-scale controls.
No tests are claimed to establish P/NP or nonstandard model independence.
"""
from itertools import product
from math import factorial
OPEN,CLOSE,POS,NEG,NAME,END=('000','001','010','011','100','101')
def encode(f):
    return ''.join(OPEN+''.join((POS if l>0 else NEG)+NAME*abs(l)+END for l in c)+CLOSE for c in f)
def parse(s):
    if len(s)%3 or set(s)-{'0','1'}: return None
    ts=[s[i:i+3] for i in range(0,len(s),3)]
    at=0; out=[]
    while at<len(ts):
        if ts[at]!=OPEN: return None
        at+=1; c=[]
        while at<len(ts) and ts[at]!=CLOSE:
            sign=ts[at]; at+=1
            if sign not in (POS,NEG): return None
            n=0
            while at<len(ts) and ts[at]==NAME: at+=1; n+=1
            if not n or at==len(ts) or ts[at]!=END: return None
            at+=1; c.append(n if sign==POS else -n)
        if at==len(ts): return None
        at+=1; out.append(c)
    return out
def vmax(f): return max((abs(l) for c in f for l in c),default=0)
def verify(f,b): return f is not None and all(any(b[abs(l)-1]==(l>0) for l in c) for c in f)
def sat(f):
    return f is not None and any(verify(f,b) for b in product([False,True],repeat=vmax(f)))
def pad(f,L):
    n=len(encode(f)); d=(L-n)//3
    assert L%3==0 and n+66<=L
    c = (3,2,1)[d%3]
    r = (d-8*c)//3
    return f+[[1,-1]]*(c-1)+[[1,-1]+[1]*r]
def greedy(f, oracle):
    p=[]; out=[]
    for i in range(1,vmax(f)+1):
        b=not oracle(f+p+[[-i]])
        p.append([i if b else -i]); out.append(b)
    return out
clauses=[[],[1],[-1],[2],[-2],[1,-1],[1,2],[-1,-2],[2,2],[-3,1]]
forms=[[]]+[[c] for c in clauses]+[[a,b] for a,b in product(clauses,repeat=2)]

from itertools import combinations
from random import Random
from math import comb

def supports(n,d):
    return [sum(1<<i for i in v) for k in range(min(d,n)+1) for v in combinations(range(n),k)]
def evalpoly(terms,x):
    return sum((x&t)==t for t in terms)&1
def ball(n,d,c):
    return [c^s for s in supports(n,d)]
def centers(n,d,e):
    b=e.bit_length();assert n>=b*(2*d+1)
    r=2*d+1
    return [sum((((1<<r)-1)<<(j*r)) for j in range(b) if (i>>j)&1) for i in range(e+1)]
def subcube_hits(n,d,e):
    b=e.bit_length(); k=d+b
    assert k<=n
    H=set()
    for a in supports(n,d):
        sel=[i for i in range(n) if a>>i&1]
        for i in range(n):
            if len(sel)>=k:break
            if i not in sel:sel.append(i)
        assert len(sel)==k
        for y in range(1<<k):
            H.add(sum(1<<i for j,i in enumerate(sel) if y>>j&1))
    return H
def exact_cube(f,mask,q,L):
    v=f+[[1,-1] if not (mask>>i)&1 else [-1,1] for i in range(q)]
    return pad(v,L)
rng=Random(1127)
poly_cases=0; ball_checks=0; min_weight_checks=0
# Exhaustive small-degree/nonzero polynomials for q<=4,d<=2.
for n in range(1,5):
    for d in range(min(n,2)+1):
        mons=supports(n,d)
        for coeff in range(1,1<<len(mons)):
            ts=[t for i,t in enumerate(mons) if coeff>>i&1]
            points=[x for x in range(1<<n) if evalpoly(ts,x)]
            assert len(points)>=1<<(n-d);min_weight_checks+=1
            for c in range(1<<n):
                assert any(evalpoly(ts,x) for x in ball(n,d,c))
                ball_checks+=1
            poly_cases+=1
# Random robust one-sided corruption (many unconstrained successes outside P).
robust=0; separation=0; sharper=0
for _ in range(120):
    d=rng.randrange(0,4);e=rng.randrange(0,4)
    n=max(1,d+e.bit_length(),(2*d+1)*e.bit_length())+rng.randrange(0,3)
    # keep domains modest; d<=3,e<=3 => n<=16
    mons=supports(n,d)
    ts=rng.sample(mons,rng.randint(1,min(len(mons),18)))
    C=centers(n,d,e)
    balls=[set(ball(n,d,c)) for c in C]
    for a,b in combinations(balls,2):
        assert not a&b;separation+=1
    B=set().union(*balls)
    pos=[x for x in B if evalpoly(ts,x)]
    assert len(pos)>=e+1
    bad=set(rng.sample(pos,e))
    # Additional arbitrary successes outside the support of P are allowed.
    def g(x):return ((evalpoly(ts,x) and x not in bad) or x==((1<<n)-1) and not evalpoly(ts,x))
    assert any(g(x) for x in B)
    robust+=1
    # Stronger origin subcube scheme with q>=d+b, even if repetition does not fit.
    n2=max(1,d+e.bit_length())+rng.randrange(0,5)
    mm=supports(n2,d);p=rng.sample(mm,rng.randint(1,min(len(mm),15)))
    H=subcube_hits(n2,d,e)
    good=[x for x in H if evalpoly(p,x)]
    assert len(good)>=e+1
    assert len(H)<=len(supports(n2,d))*(1<<(d+e.bit_length()))
    sharper+=1
print(f'{poly_cases} exhaustive nonzero low-degree polynomials, {ball_checks} translated hitting checks, {min_weight_checks} minimum-distance checks')
print(f'{robust} sparse one-sided corruption controls, {separation} disjoint center-pair checks, {sharper} sharper origin-subcube controls')
# Actual grammar and witness projection on varying masks.
cube_checks=0;proj_checks=0
for f in forms:
    for q in range(5):
        rawlen=len(encode(f))+24*q+66
        for x in range(1<<q):
            g=exact_cube(f,x,q,rawlen)
            raw=encode(g);assert len(raw)==rawlen and parse(raw)==g
            assert sat(g)==sat(f)
            assert vmax(g)==max(vmax(f),1)
            for b in product([False,True],repeat=vmax(g)):
                if verify(g,b):
                    assert verify(f,b[:vmax(f)]);proj_checks+=1
            cube_checks+=1
print(f'{cube_checks} exact native padding cube controls, {proj_checks} verified witness projections')
# Sharp obstruction for sparse negative-only expansions: delta_A equals
# product of (1+x_i) outside A times product x_i inside A. Expanding x_i as
# 1+(1+x_i) gives 2^|A| terms each with only negative literal factors.
expand=0
for n in range(1,9):
    for A in range(1<<n):
        neg=((1<<n)-1)^A
        terms=[]
        sub=A
        while True:
            terms.append(neg|sub)
            if sub==0:break
            sub=(sub-1)&A
        assert len(terms)==1<<A.bit_count()
        for x in range(1<<n):
            y=((1<<n)-1)^x
            assert evalpoly(terms,y)==(x==A);expand+=1
print(f'{expand} sparse negative-conjunction unique-support expansion controls')
