"""Closed arithmetic expression controls for actual formed join/slice.
These test numerical formulas and native parser transport; not an AST evaluator."""
from pathlib import Path
import itertools,random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
def raw(fs):return bytes(Q.mark(Q.N.encode_formula([[(abs(x)-1,x>0) for x in c] for c in fs])))
def mark(a):return sum(int(b)<<j for j,b in enumerate(a))+(1<<len(a))
def bits(n):return [(n>>j)&1 for j in range(n.bit_length())]
def marker(a):return 1<<((a>>1).bit_length())
def concat(a,b):return a+(b-1)*marker(a)
def join(a,b):return a+(b-1+marker(b))*marker(a)
def slice_(c,w,d):
    # actual packed bit comprehension with marker at size(c)-1
    return sum((1 if j==c.bit_length()-1 else w>>(d+j)&1)<<j for j in range(c.bit_length()))
def val(f,a):return bool(Q.val(raw(f),bytes(Q.mark(a))))
def width(f):return max((abs(x) for c in f for x in c),default=0)
def join_cnf(f,g):
    p,q=width(f),width(g);j=p+q+1
    return f+[[((abs(x)+p) if x>0 else -(abs(x)+p)) for x in c] for c in g]+[[j,-j]]
pairs=projs=0
for p in range(5):
    for q in range(5):
        for a in itertools.product((0,1),repeat=p):
            for b in itertools.product((0,1),repeat=q):
                A,B=mark(a),mark(b)
                assert bits(concat(A,B))==list(a+b)+[1]
                assert bits(join(A,B))==list(a+b)+[0,1]
                assert slice_(A,join(A,B),0)==A
                assert slice_(B,join(A,B),p)==B
                pairs+=1;projs+=2
rng=random.Random(2715)
native=0
for _ in range(80):
    a=[rng.randrange(2) for _ in range(rng.randrange(0,7))]
    b=[rng.randrange(2) for _ in range(rng.randrange(0,7))]
    f=[[j+1 if bit else -(j+1)] for j,bit in enumerate(a)]
    g=[[j+1 if bit else -(j+1)] for j,bit in enumerate(b)]
    A,B=mark(a),mark(b);W=join(A,B)
    assert val(f,a) and val(g,b) and val(join_cnf(f,g),bits(W)[:-1])
    assert val(f,bits(slice_(A,W,0))[:-1]) and val(g,bits(slice_(B,W,len(a)))[:-1])
    native+=5
print('numeric marked join/concat pairs',pairs,'paid slice projections',projs,'actual native CNF value checks',native)
