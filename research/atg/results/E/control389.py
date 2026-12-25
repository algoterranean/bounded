"""Tiny native CNF projection control for E389; toy function is NOT one-way."""
import sys
from pathlib import Path
from itertools import product
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "baseline" / "Track_A"))
from checks import cnf, parse, V

# x1,x2 inputs; z3=x1 AND x2; z4=NOT x1; output=(z3,z4).
def f(x):
    return (x[0] & x[1], 1-x[0])

def clauses(y, repeats):
    return [(-3,1),(-3,2),(3,-1,-2),(-4,-1),(4,1),
            (3 if y[0] else -3,), (4 if y[1] else -4,)] + [(1,-1)]*repeats

for repeats in (0,1,5,20):
    forms=[cnf(clauses(y,repeats)) for y in product((0,1),repeat=2)]
    assert len(set(map(len,forms)))==1
    for x in product((0,1),repeat=2):
        y=f(x); F=cnf(clauses(y,repeats)); a=x+y
        assert V(F,''.join(map(str,a)))
        assert parse(F)[1]==4
        for other in product((0,1),repeat=4):
            if V(F,''.join(map(str,other))):
                assert f(other[:2])==y and other[2:]==y
    # All images/satisfying certificates are exact; nonimage clauses false.
    for y in product((0,1),repeat=2):
        F=cnf(clauses(y,repeats))
        assert any(V(F,''.join(map(str,a))) for a in product((0,1),repeat=4)) == any(f(x)==y for x in product((0,1),repeat=2))
print("E389 native control passed: 4 padding widths, all toy inputs/outputs and certificates")
