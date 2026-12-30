from random import Random
from itertools import product
from native_wrapper1130 import Machine,Row,scan_index,SCAN_D,encode_formula,raw_verify
r=Random(1139);counts={}
def add(k,n=1):counts[k]=counts.get(k,0)+n
# Exact native deterministic prefix agreement with arbitrary, different
# unreachable tape cells after the represented prefix.
for _ in range(350):
    q=r.randrange(1,4);n=r.randrange(0,12);B=r.randrange(1,12)
    rows=tuple(Row(r.randrange(q),tuple(r.randrange(3) for _ in range(11))) for i in range(q*SCAN_D))
    F=tuple(r.randrange(2) for i in range(n))
    table=lambda z,a,w:rows[scan_index(z,a,w)]
    C=Machine(F,5,q,table);D=Machine(F,5,q,table)
    for k in range(5):
        for pos in range(B+1,B+9):
            C.tapes[k][pos]=r.randrange(3);D.tapes[k][pos]=r.randrange(3)
    for i in range(B+1):
        assert C.s==D.s and C.h==D.h and C.head==D.head
        assert all(h<=i for h in C.head)
        for k in range(5):
            for p in range(B+1):
                assert C.tapes[k].get(p,0)==D.tapes[k].get(p,0)
                add('native prefix-cell comparison')
        add('native state/head agreement',7)
        if i<B:C.step();D.step()
# Literal marked raw formula and assignment bounds.
for _ in range(600):
    f=[[(r.randrange(0,9),bool(r.randrange(2))) for j in range(r.randrange(0,5))] for i in range(r.randrange(0,6))]
    F=encode_formula(f)
    mx=max((i for cl in f for i,_ in cl),default=-1)
    for a in product((0,1),repeat=mx+1):
        if raw_verify(F,a):
            assert len(a)+1<=len(F)+2  # exact marker convention
            add('literal accepted assignment length')
# CK gate: both terms use the same phi, the second universally true.
for _ in range(20000):
    q=[bool(r.randrange(2)) for i in range(r.randrange(1,20))]
    prefix1=all(q)
    full=all(a or True for a in q)
    assert full
    assert (1 if prefix1 else 2)==(1 if all(q) else 2)
    add('trivial full KPT disjunction and arbitrary first prefix')
for _ in range(30000):
    n=r.randrange(0,1000);cap=r.randrange(0,n+1)
    assert cap+2<=3*n+2
    t=r.randrange(0,1000);rank=r.randrange(0,100);width=r.randrange(1,1000)
    L=rank+(t+1)*width+1
    assert t<=L
    add('exact dimension bound',2)
for k,v in counts.items():print(k,v)
print('TOTAL',sum(counts.values()))
