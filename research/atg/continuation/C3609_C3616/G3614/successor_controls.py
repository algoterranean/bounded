"""Exact mathematical mirror of archived bisection witness (not extraction)."""
from itertools import product

def successor_boundary(y,p):
    assert p(0) and not p(y)
    z=0
    L=y.bit_length()
    for j in range(1,L+1):
        delta=(1<<L)>>j
        trial=min(z+delta,y)
        if p(trial):z+=delta
        assert p(min(z,y))
        assert not p(min(z+delta,y))
    assert z<y and p(z) and not p(z+1)
    return z

patterns=multi=arith=0
for y in range(1,13):
    for mid in product((False,True),repeat=y-1):
        tbl=(True,*mid,False)
        b=successor_boundary(y,tbl.__getitem__)
        assert tbl[b] and not tbl[b+1]
        patterns+=1
        multi+=sum(a and not c for a,c in zip(tbl,tbl[1:]))>1
for y in range(1,2049):
    for m in (2,3,5,7,11):
        for a in (0,1,m-1):
            def p(x,m=m,a=a):return x==0 or (x+a)%m==0
            if not p(y):
                successor_boundary(y,p);arith+=1
print("arbitrary successor truth tables",patterns,"multiple boundary patterns",multi,
      "parameterized arithmetic brackets",arith)
