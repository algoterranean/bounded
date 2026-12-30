"""Finite actual raw divisor keys and dense native prefix machine.
The finite fixture is not scalable arithmetic circuit compilation."""
from pathlib import Path
from itertools import product
from math import gcd
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N

def bits(x,k): return tuple(bool(x>>i&1) for i in range(k))
h=6; known=(5,); width=6
def visible(y):
    left=y; A=[]
    for p in known:
        while left%p==0: A.append(p);left//=p
    while left%h==0:A.append(h);left//=h
    if left==1:return A,None
    g=gcd(left,h)
    if 1<g<h:return None,g
    raise ValueError('outside admitted smooth keys')

def header(y):
    return [[(0,b),(0,not b)] for b in bits(y,width)]
def raw(y):
    clauses=header(y)
    for x in range(2**width):
        if not (1<x<y and y%x==0):
            clauses.append([(i,not b) for i,b in enumerate(bits(x,width))])
    return N.encode_formula(clauses)
def prefix_machine(words):
    prefixes=[()]
    for w in words:
        for i in range(1,len(w)):
            if w[:i] not in prefixes:prefixes.append(w[:i])
    q=1+len(prefixes);rows=[]
    lookup={p:i+1 for i,p in enumerate(prefixes)}
    for z in range(q):
        for a in range(4):
            if z==0:d=lookup[()] if a==0 else q+1
            else:
                p=prefixes[z-1]+(a-1,)
                d=(q if p in words else lookup.get(p,q+1)) if a in (1,2) else q+1
            rows.extend([N.Row(d,(0,)*5+(2,)+(1,)*5)]*243)
    return N.serialize(rows,q,5)
ys=(1,5,6,25,30,36,2,3,10,15,18)
pos=[]
for y in ys:
    atoms,g=visible(y)
    if atoms is not None and len(atoms)>1:pos.append(tuple(N.encode_formula(header(y))))
# Canonical keys share fixed-width header grammar. The machine implements
# the finite candidate's signs on every admitted unsplit key.
E=prefix_machine(pos)
q,tab=N.parse(E,5)
rawchecks=packets=split=0
for y in ys:
    A,g=visible(y);F=raw(y)
    for x in range(2**width):
        assert N.raw_verify(F,bits(x,width))==(1<x<y and y%x==0)
        rawchecks+=1
    if g is not None:
        assert h%g==0 and 1<g<h;split+=1
        continue
    M=N.Machine(F,5,q,lambda z,a,w:tab[N.scan_index(z,a,w)])
    H=[Q.snap(M)]
    while M.s<q:
        M.step();H.append(Q.snap(M))
    sign=M.s==q
    assert sign==(len(A)>1)
    w=bits(A[0],width) if sign else bits(0,width)
    rec=Q.build(E,F,H,2,w if sign else None)
    assert Q.check_q(E,Q.mark(F),Q.mark([1,1]),Q.mark(w),rec,(q,tab));packets+=1
    if y==h:
        # Same native NO terminal, same record, but valid submitted
        # divisor invalidates exact Q: factor extraction, not new history.
        assert not Q.check_q(E,Q.mark(F),Q.mark([1,1]),Q.mark(bits(2,width)),rec,(q,tab));packets+=1
    print('key',y,'visible atoms',A,'terminal',sign,'elapsed',M.t,'raw bits',len(F))
print('actual raw Val checks',rawchecks,'physical Q checks',packets,'split extracts',split,'same machine bits',len(E))
