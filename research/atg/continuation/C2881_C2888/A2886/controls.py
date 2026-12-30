"""Exact native raw Boolean-prefix recurrence and modular wrap counterexample."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
checks=0
for clauses in [
    [[(0,True)]], [[(0,False)]],
    [[(0,True)],[(0,False)]],
    [[(0,True),(1,False)],[(0,False),(1,True)]],
    [[(0,True),(1,True)],[(1,False),(2,True)],[(2,False)]]
]:
    F=N.encode_formula(clauses);n=1+max(v for c in clauses for v,_ in c)
    p=2**n+1  # enough for integer no-wrap, no primality premise in kernel
    D={}
    for i in range(n,-1,-1):
        for w in product((0,1),repeat=i):
            if i==n:D[w]=int(N.raw_verify(F,w));checks+=1
            else:D[w]=(D[w+(0,)]+D[w+(1,)])%p
            assert D[w]<=2**(n-i)
            if i<n:assert D[w]==D[w+(0,)]+D[w+(1,)]
    assert D[()]==sum(N.raw_verify(F,w) for w in product((0,1),repeat=n))
    if D[()]==0:assert all(D[w]==0 for w in D)
    print('native raw',len(F),'n',n,'root',D[()],'prefix states',len(D))
F=N.encode_formula([[(0,True),(0,False)]])
assert all(N.raw_verify(F,(b,)) for b in (0,1))
assert (1+1)%2==0
print('native satisfiable wrap counterexample with p=2, n=1: leaves1,1 root0')
print('native leaf Val checks',checks)
