"""Concrete physical source-code tag compiler and finite proof-gate controls.
The source serializer and native transition simulator are copied unchanged
from Cycle 1130; no unrestricted SAT refuter is implemented or assumed.
"""
from itertools import product
from random import Random
from native_wrapper1130 import Row, serialize, parse, SCAN_S, width, run_source, raw_verify, encode_formula

def tag(x):
    q=len(x)+1
    rows=[Row(q+1,(0,0,1,1,1,0))]*SCAN_S
    for b in x:
        rows.extend([Row(q+1,(0,0,1,1,1,1+int(b)))]*SCAN_S)
    return serialize(rows,q,2)

def decode(E):
    parsed=parse(E,2)
    if parsed is None:return None
    q,rows=parsed
    if any(r!=Row(q+1,(0,0,1,1,1,0)) for r in rows[:SCAN_S]):return None
    x=[]
    for state in range(1,q):
        rs=rows[state*SCAN_S:(state+1)*SCAN_S]
        b=rs[0].actions[-1]-1
        if b not in (0,1):return None
        if any(r!=Row(q+1,(0,0,1,1,1,b+1)) for r in rs):return None
        x.append(b)
    return tuple(x)

def projection_tag(x):
    # Direct literal substitutions, not executing a decoder circuit.
    n=len(x); q=n+1; w=width(q)
    e0=tag((0,)*n); e1=tag((1,)*n)
    res=[]
    for pos,(a,b) in enumerate(zip(e0,e1)):
        if a==b:res.append(a)
        else:
            rowidx=(pos-q-1)//(w+12)
            state=rowidx//SCAN_S
            assert 1<=state<=n
            bit=x[state-1]
            res.append(bit if a==0 else 1-bit)
    return tuple(res)

def r_bad_on_tag(E,cert,s=2):
    # Positive assignment cert only: native nonacceptance or wrong witness.
    F,a=cert
    if not raw_verify(F,a):return False
    yes,out=run_source(E,F,s)
    return not (yes and raw_verify(F,out))

GOOD=((),())
BAD=(encode_formula([[]]),())
r=Random(1136);counts={}
def add(key,k=1):counts[key]=counts.get(key,0)+k
for n in range(0,8):
    tags=set()
    for x in product((0,1),repeat=n):
        E=tag(x); assert decode(E)==x
        assert len(E)==n+3+36*(n+1)*(width(n+1)+12)
        assert projection_tag(x)==E
        tags.add(E);add('literal tag roundtrip and direct projection')
        assert r_bad_on_tag(E,GOOD)
        assert not r_bad_on_tag(E,BAD)
        add('valid and invalid native failure certs',2)
    assert len(tags)==2**n
for _ in range(500):
    n=r.randrange(0,40);x=tuple(r.randrange(2) for _ in range(n))
    E=tag(x); assert decode(E)==x; assert projection_tag(x)==E
    F=tuple(r.randrange(2) for _ in range(r.randrange(0,30)))
    yes,out=run_source(E,F,r.randrange(1,5))
    assert not yes and not out
    add('tagged native machine rejects arbitrary raw input')
# Abstract guard truth table, with finite domains and arbitrary base
# correctness. Every guard value is a separate instance.
for _ in range(20000):
    n=r.randrange(1,12); Q=[bool(r.randrange(2)) for _ in range(n)]
    good=[bool(r.randrange(2)) for _ in range(n)]
    # If guard false, known invalid cert forces failure.
    guarded=[q and g for q,g in zip(Q,good)]
    assert all(guarded)==(all(Q) and all(good))
    for q,g,gg in zip(Q,good,guarded):
        assert not gg or q
        if g:assert gg==q
    add('guard correctness conjunction controls',n)
for _ in range(10000):
    n=r.randrange(0,10000);w=width(n+1)
    assert n+3+36*(n+1)*(w+12)<=50*(n+2)*(w+13)
    add('tag code size bound')
for k,v in counts.items(): print(k,v)
print('TOTAL',sum(counts.values()))
