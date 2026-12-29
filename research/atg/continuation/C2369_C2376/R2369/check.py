"""Real native exact-match trie, same-raw late challenge, and cube escape controls."""
from pathlib import Path
from itertools import product
from math import ceil,log2
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import enc,Q,N
P=Q.P

def key(a): return enc([[(i,b)] for i,b in enumerate(a)])
def compile_trie(keys):
    # Start marker consumes one step, each subsequent bit advances trie,
    # exact matching on actual end marker. No fallback on nonmatches.
    keys={tuple(Q.unmark(f)) for f in keys}
    prefixes={():1}
    for f in sorted(keys):
        for j in range(1,len(f)+1):
            if f[:j] not in prefixes:prefixes[f[:j]]=len(prefixes)+1
    q=len(prefixes)+1
    rows=[]
    for s in range(q):
        for a in range(4):
            move=1
            if s==0: d=1 if a==0 else q+1;move=2 if a==0 else 1
            else:
                v=next(v for v,i in prefixes.items() if i==s)
                if a==3:d=q if v in keys else q+1
                elif a in (1,2):
                    d=prefixes.get(v+(a-1,),q+1);move=2 if d<q else 1
                else:d=q+1
            row=N.Row(d,(0,)*5+(move,)+(1,)*5)
            rows.extend([row]*243)
    rows=tuple(rows);E=N.serialize(rows,q,5)
    assert N.parse(E,5)==(q,rows)
    return E,(q,rows),Q.mark((1,1))

def run(E,ep,u,F,w):
    q,rows=ep;raw=tuple(Q.unmark(F))
    M=N.Machine(raw,5,q,lambda s,a,b:rows[N.scan_index(s,a,b)])
    snaps=[P.snap(M)]
    while M.s<q:
        M.step();snaps.append(P.snap(M));assert M.t<=len(raw)+2
    if M.s==q:
        assert Q.val(F,w)
        z=Q.packet(P.build(E,raw,snaps,len(Q.unmark(u)),tuple(Q.unmark(w))))
    else:
        z=Q.packet(P.build(E,raw,snaps,len(Q.unmark(u)),None))
    return z,M.s==q

def first_missing(E,ep,u):
    # Candidate-specific challenge routine is uniform polynomial in literal E.
    # For trie family at most q accepted words (distinct terminal-bearing prefixes).
    q,rows=ep;width=(q+1).bit_length()
    for i in range(q+1):
        a=tuple((i>>b)&1 for b in range(width));F=key(a);w=Q.mark(a)
        raw=tuple(Q.unmark(F))
        M=N.Machine(raw,5,q,lambda s,a,b:rows[N.scan_index(s,a,b)])
        M.run(len(raw)+2)
        if M.s==q+1:return F,w
    raise AssertionError('not a finite matching trie')

packets=bits=0
for A in (((0,),),((0,),(1,)),((0,0),(1,1))):
    E,ep,u=compile_trie([key(a) for a in A])
    for a in A:
        F=key(a);w=Q.mark(a);z,yes=run(E,ep,u,F,w)
        assert yes and Q.qcheck(E,u,F,w,z,ep)
        packets+=1;bits+=len(z)
    F,w=first_missing(E,ep,u)
    assert Q.val(F,w)
    z,yes=run(E,ep,u,F,w)
    assert not yes and Q.qcheck(E,u,F,bytearray(),z,ep)
    assert not Q.qcheck(E,u,F,w,z,ep)
    z2,yes2=run(E,ep,u,F,w);assert z==z2 and not yes2
    packets+=2;bits+=len(z)+len(z2)
    print('actual trie q',ep[0],'keys',len(A),'same-raw late upgrade rejected',True,flush=True)
print('actual complete physical Q packets',packets,'bits',bits,flush=True)
# Injective forced keys on genuine Val, including independently varying tail.
checks=0
for width in (1,2,3,4,5,6):
    dom=list(product((0,1),repeat=width))
    raws={key(a):a for a in dom};assert len(raws)==len(dom)
    for f,a in raws.items():
        for b in dom:assert bool(Q.val(f,Q.mark(b)))==(a==b);checks+=1
    for k in range(1,min(len(dom),8)+1):
        catalog=set(list(raws)[:k])
        for first in (0,1):
            mask=[a for a in dom if a[0]==first]
            good=[a for a in mask if key(a) not in catalog]
            assert len(good)>=len(mask)-k
print('exact injective raw/marked Val tests',checks,flush=True)
