from itertools import product,combinations
from math import comb
from fractions import Fraction
from random import Random
rng=Random(1595)
def subsets(m,t):
    for k in range(min(t,m)+1):
        for a in combinations(range(m),k):
            yield sum(1<<i for i in a)
def submask(a):
    b=a
    while True:
        yield b
        if not b:return
        b=(b-1)&a
def coeffs(m,t,eval):
    out={}
    for a in subsets(m,t):
        z=sum((-1)**((a^b).bit_count())*eval(b) for b in submask(a))
        if z:out[a]=z
    return out
def evaluate(c,b):return sum(v for a,v in c.items() if a&b==a)
def mean(c,m,ones,zeros):
    return sum(Fraction(v,2**(a&~(ones|zeros)).bit_count()) for a,v in c.items() if not a&zeros)
def greedy(c,m):
    ones=zeros=0
    init=mean(c,m,0,0)
    for i in range(m):
        b=1<<i
        l=mean(c,m,ones,zeros|b);r=mean(c,m,ones|b,zeros)
        assert (l+r)/2==mean(c,m,ones,zeros)
        if r>=l:ones|=b
        else:zeros|=b
    assert evaluate(c,ones)>=init
    return ones
def val(cnf,b):
    return all(any(bool(b&(1<<i))==sign for i,sign in c) for c in cnf)
def violated(cnf,b):
    return sum(not any(bool(b&(1<<i))==sign for i,sign in c) for c in cnf)
def bon(v,k):return sum((-1)**j*comb(v,j) for j in range(min(v,2*k+1)+1))
cases=points=positive=high_degree=0
for m in range(2,9):
    for _ in range(30):
        width=rng.randint(1,min(4,m))
        cnf=[[(i,bool(rng.randrange(2))) for i in rng.sample(range(m),width)] for j in range(rng.randint(1,7))]
        for k in (0,1,2):
            t=min(m,(2*k+1)*width)
            P=lambda b:bon(violated(cnf,b),k)
            c=coeffs(m,t,P)
            for b in range(1<<m):
                assert evaluate(c,b)==P(b)<=val(cnf,b)
                points+=1
            delta=mean(c,m,0,0)
            assert delta==Fraction(sum(P(b) for b in range(1<<m)),1<<m)
            assert delta<=Fraction(sum(val(cnf,b) for b in range(1<<m)),1<<m)
            if delta>0:
                assert val(cnf,greedy(c,m))
                positive+=1
            cases+=1
for width,h in ((3,2),(3,3),(4,3),(4,4)):
    m=width*h
    cnf=[[(i,True) for i in range(j*width,(j+1)*width)] for j in range(h)]
    assert h<2**width
    c=coeffs(m,width,lambda b:1-violated(cnf,b))
    assert mean(c,m,0,0)==1-Fraction(h,2**width)>0
    assert val(cnf,greedy(c,m))
    # Full-support monomial coefficient in AND of disjoint ORs:
    assert sum((-1)**((2**m-1^b).bit_count())*val(cnf,b) for b in range(1<<m))==(-1)**(h*(width-1))
    high_degree+=1
rtests=rcells=0
for modulus in (2,4,8,3,9,27):
    for m in range(1,8):
        for q in range(m+1):
            for _ in range(8):
                c={a:rng.randrange(modulus) for a in subsets(m,q)}
                ev=lambda b:evaluate(c,b)%modulus
                out=coeffs(m,q,ev)
                assert all(out.get(a,0)%modulus==v for a,v in c.items())
                support=sum(ev(b)!=0 for b in range(1<<m))
                if any(c.values()):assert support>=2**(m-q)
                if all(ev(b)==0 for b in subsets(m,q)):assert support==0
                rtests+=1
                rcells+=2**m
print('Bonferroni source CNF cases',cases,'literal truth checks',points,'strict positive greedy witnesses',positive,'high full-degree controls',high_degree)
print('Prime-power polynomial cases',rtests,'Boolean cells',rcells)
