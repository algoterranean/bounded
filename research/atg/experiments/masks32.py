"""Finite replication extracted from results/A/cycle32.md. Run with assertions enabled."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf, V
tests = 0
for clauses in [[[1,-2],[3]], [[-4,2],[1,-1]], [[1],[5]], []]:
    f = cnf(clauses)
    a = '1'*max((abs(i) for c in clauses for i in c),default=0)
    assert V(f,a)
    for N in range(len(f)):
        l = 3*(max(N-30,0)//3)
        g = f[:l]
        if g and not g.endswith('001'):
            if g[-3:] in ('010','011'): g += '100'
            if g.endswith('100'): g += '101'
            g += '010100101001'
        assert l<=len(g)<=N and any(V(g,a[:i]) for i in range(len(a)+1))
        tests += 1
balanced = 0
for c in product(range(4),repeat=4):
    if any(i==v for i,v in enumerate(c)): continue
    for I in range(1,16):
        if any((I>>i)&(I>>v)&1 for i,v in enumerate(c)): continue
        counts = [0]*16
        for x in range(16):
            m = sum((((x>>i)^(x>>v))&1)<<i for i,v in enumerate(c))
            counts[m&I]+=1
        assert all(n in (0,16>>I.bit_count()) for n in counts)
        balanced += 1
checked = 0
for mask in range(64):
    for a,b in product(range(64),repeat=2):
        def full(z):
            u = a^sum(((z>>i)&1)<<(2*i) for i in range(3))
            v = b^sum(((z>>i)&1)<<(2*i+1) for i in range(3))
            return all(row not in (0,mask) for row in (u,v,u^v))
        assert any(full(z) for z in range(8))
        checked += 1
print(tests, balanced, checked)
