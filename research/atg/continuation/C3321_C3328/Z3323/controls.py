"""Independent literal unary-name historical raw restriction + greedy."""
from pathlib import Path
import sys
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def parse(F):
    if len(F)%3 or any(b not in (0,1) for b in F):return None
    ts=[4*F[i]+2*F[i+1]+F[i+2] for i in range(0,len(F),3)]
    i=0;C=[]
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;c=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return None
            b=int(ts[i]==2);i+=1;j=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==j or i==len(ts) or ts[i]!=5:return None
            c.append((i-j-1,b));i+=1
        if i==len(ts):return None
        i+=1;C.append(c)
    return C

def width(C):return max((i+1 for c in C for i,b in c),default=0)
def raw_query(F,p):
    C=parse(F)
    if C is None or len(p)>width(C):return N.encode_formula([[]])
    # Direct physical concatenation, original formula unchanged.
    return F+N.encode_formula([[(i,b)] for i,b in enumerate(p)])
def sat(F):
    C=parse(F)
    return C is not None and any(N.raw_verify(F,a) for a in product((0,1),repeat=width(C)))
def greedy(F):
    C=parse(F);p=()
    for i in range(width(C)):
        p+=(int(not sat(raw_query(F,p+(0,)))),)
    return p if N.raw_verify(F,p) else None

forms=[[],[[]], [[(0,0)]], [[(0,1)]], [[(2,1)]], [[(0,0)],[(0,1)]],
       [[(2,0),(0,1)],[(0,0),(1,1)]], [[(1,1)],[(3,0)]], [[(3,1),(3,0)]]]
# exhaustive tiny CNF family, repeated unit names and skipped names.
clauses=[[],[(0,0)],[(0,1)],[(1,0)],[(1,1)],[(0,0),(1,1)],[(0,1),(1,0)]]
forms.extend([list(c) for k in range(3) for c in product(clauses,repeat=k)])
queries=comp=greed=bad=0
for C in forms:
    F=N.encode_formula(C);w=width(C)
    assert parse(F)==C
    outs=list(product((0,1),repeat=w))
    for j in range(w+1):
        for p in product((0,1),repeat=j):
            H=raw_query(F,p);assert parse(H)==C+[[(i,b)] for i,b in enumerate(p)]
            assert width(parse(H))==w
            assert len(H)+3<=(len(F)+3)**3
            queries+=1
            for a in outs:
                assert N.raw_verify(H,a)==(N.raw_verify(F,a) and a[:j]==p)
                comp+=1
    a=greedy(F)
    assert (a is not None)==sat(F)
    if a is not None:assert N.raw_verify(F,a);greed+=1
    assert not sat(raw_query(F,(0,)*(w+1)));bad+=1
F=N.encode_formula([[(0,1)]])
for L in (F[:-1],F+(0,), (1,1,1), (0,1,0), (0,0,0)):
    assert parse(L) is None and not sat(raw_query(L,()));bad+=1
print("historical actual raw queries",queries,"exact Val comparisons",comp,
      "validated greedy positives",greed,"malformed/overlong rejects",bad)
