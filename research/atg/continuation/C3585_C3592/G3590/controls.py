"""Differential control of specialized paid physical trace bit query.

Uses the pinned historical native simulator/physical Q packer and exact
SD/ConePack projection mirrors. The compiler is Lean source, not extracted
Python. Physical index and horizon carriers are actual length words.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def sd(a,b):
    return tuple(c for x in a for c in (x,x))+(0,1)+tuple(b)

def split_sd(w):
    a=[];i=0
    while i+1<len(w) and w[i]==w[i+1]:
        a.append(w[i]);i+=2
    assert w[i:i+2]==(0,1)
    return tuple(a),w[i+2:]

def sd_input(J,E,F,T):return sd(J,sd(E,sd(F,sd(T,()))))

def cone(xs):
    if not xs:return (1,)
    a,*tail=xs
    return (1,)*len(a)+(0,)+tuple(a)+cone(tail)+(1,)

def cone_read(w):
    if w==(1,):return []
    k=w.index(0)
    assert w[-1]==1
    return [w[k+1:k+1+k]]+cone_read(w[k+1+k:-1])

@lru_cache(None)
def native(q,yes):
    rows=[]
    for s in range(q):
        dest=s+1 if s+1<q else q+(not yes)
        rows.extend([N.Row(dest,(0,)*5+(1,)+(1,)*5)]*(4*3**5))
    return tuple(N.serialize(rows,q,5))

@lru_cache(None)
def g(E,Fm,T):
    if not Fm:return ()
    F=Q.unmark(Fm);q,rows=N.parse(E,5)
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    for _ in T:M.step();H.append(Q.snap(M))
    return tuple(Q.pack(E,F,H))

def query(w):
    J,w=split_sd(w)
    E,w=split_sd(w)
    F,w=split_sd(w)
    T,w=split_sd(w)
    assert not w
    packed=cone([E,F,T])
    assert cone_read(packed)==[E,F,T]
    Z=g(*cone_read(packed))
    return Z[len(J):len(J)+1]==(1,)

cases=bits=zero=variants=0
for q,yes,F in product((1,2,3,4),(False,True),
        (N.encode_formula([]),N.encode_formula([[(0,1)]]),(0,1,0,1))):
    E=native(q,yes); Fm=tuple(Q.mark(F)); T=(0,)*(q-1)+(1,)
    Z=g(E,Fm,T)
    positions=range(len(Z)) if q==1 else sorted(set([0,1,len(Z)//2,len(Z)-2,len(Z)-1,*range(0,len(Z),19)]))
    for j in positions:
        b=Z[j]
        J=() if j==0 else (0,)*(j-1)+(1,)
        assert query(sd_input(J,E,Fm,T))==bool(b)
        bits+=1
        if j in (0,len(Z)-1):
            assert query(sd_input((1,)*j,E,Fm,(1,)*q))==bool(b)
            variants+=1
    for j in (0,1,q):
        assert not query(sd_input((1,)*j,E,(),T))
        zero+=1
    cases+=1
print('native traced words',cases,'exact formed-query positions',bits,
      'alternative paid carrier patterns',variants,'zero-F bit rejections',zero)
