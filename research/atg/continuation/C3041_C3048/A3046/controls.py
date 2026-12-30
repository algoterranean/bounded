"""Finite actual raw-Val sanity control for committed table; not a
simulation of the Kleene fixed point or infinite time."""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def gen(m):
    clauses=[[(0,bool(m%2))]]
    if m%5==0: clauses.append([(0,not bool(m%2))])
    return N.encode_formula(clauses)
def mask(m):return m%3!=0
def witness(m):
    for a in itertools.product((0,1),repeat=1):
        if N.raw_verify(gen(m),a):return tuple(a)
    return None
anchor=1
assert mask(anchor) and witness(anchor) is not None
checks=tables=rows=0
for T in (0,1,3,9,25,80):
    for B in (0,1,2,4,9,15):
        fixed={anchor:witness(anchor)}
        m=max(T,anchor)+1
        extra=[]
        while len(extra)<=B:
            w=witness(m)
            if mask(m) and w is not None:
                fixed[m]=w;extra.append(m)
            m+=1
        for j in range(m+5):
            # Actual program waits at most j steps for fixed b(self);
            # anchor bypasses the wait. All chosen new indices > T.
            out=fixed.get(j) if j>=T or j==anchor else None
            hit=out is not None and N.raw_verify(gen(j),out)
            assert hit==(j in fixed)
            checks+=1
        assert len(set(extra))==B+1 and all(j>T for j in extra)
        tables+=1;rows+=len(extra)
print('actual raw-Val table checks',checks,'convergence fixtures',tables,'extra distinct witnesses',rows)
