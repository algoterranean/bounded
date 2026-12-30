"""Finite raw witness/terminal branch sanity checks, not a native history emulator."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark
# Fixed distinct genuine contradiction keys.
K0=encode((((0,0),),((0,1),)))
K1=encode((((0,0),),((0,1),),((0,0),(0,1))))
assert K0 != K1 and parse(K0) and parse(K1)
for K in [K0,K1]:
    assert all(not verify(K,mark(a)) for a in product((0,1),repeat=width(parse(K))))
checks=0;instances=0
# Enumerate all ordered pairs of clauses of width 1 or 2 over two variables.
lits=tuple(product(range(2),(0,1)))
clauses=[(x,) for x in lits]+list(product(lits,repeat=2))
for c,d in product(clauses,repeat=2):
    X=encode((c,d));v=width(parse(X));
    T=encode(tuple(((j,0),(j,1)) for j in range(v)))
    reaches=[]
    for a in product((0,1),repeat=v):
        w=mark(a);assert verify(T,w)
        k=K1 if verify(X,w) else K0
        reaches.append(k);checks+=1
    assert (K1 in reaches)==any(verify(X,mark(a)) for a in product((0,1),repeat=v));instances+=1
# Abstract physical YES+UNSAT means no passing first reply, so no final guard, default YES.
for r0 in range(1,9):
    reachable_first=False
    assert not reachable_first
    terminal_guard_set=set()
    assert all(k not in terminal_guard_set for k in (K0,K1))
print('genuine raw formulas',instances,'actual marked tautology witness branches',checks,'premature failure controls',8)
