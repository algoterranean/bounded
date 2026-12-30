"""Actual finite native delay-table calibration; the general universal selector
interpreter is the ordinary machine construction in NOTE, not this fixture."""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def key(n,k):
    return Q.mark(N.encode_formula([[(0,1)],[(0,0)],[(n,1)],[(k,0)]]))
def stage(n,k):
    # first two selectors then default; for n=2 fallback at stage 2
    for i in range(1,n+1):
        if i==n or k==(0 if i==1 else n if i==2 else 1):return i
    raise AssertionError()
def delay(n,k):
    return sum(n**i for i in range(1,stage(n,k)+1))
keys={tuple(Q.unmark(key(n,k))):(n,k) for n in (2,3) for k in range(n+1)}
prefixes={():1}
for raw in keys:
    for i in range(1,len(raw)+1):
        if raw[:i] not in prefixes:prefixes[raw[:i]]=len(prefixes)+1
base=len(prefixes)+1;mx=max(delay(n,k) for n,k in keys.values());q=base+mx+1
names={v:k for k,v in prefixes.items()};rows=[]
for s in range(q):
 for a in range(4):
    d=q+1;im=1
    if s==0:
        if a==0:d=1;im=2
    elif s<base:
        v=names[s]
        if a==3 and v in keys:d=base+delay(*keys[v])
        elif a in (1,2) and v+(a-1,) in prefixes:d=prefixes[v+(a-1,)];im=2
    else:d=s-1 if s>base else q+1
    r=N.Row(d,(0,)*5+(im,)+(1,)*5);rows.extend([r]*243)
rows=tuple(rows);E=N.serialize(rows,q,5);ep=N.parse(E,5);assert ep==(q,rows)
count=bits=0
for raw,(n,k) in keys.items():
    F=Q.mark(raw);u=Q.mark((1,)*(n*n+10))
    m=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    h=[P.snap(m)]
    while m.s<q:m.step();h.append(P.snap(m))
    assert m.s==q+1 and m.t==len(raw)+3+delay(n,k)
    z=Q.packet(P.build(E,raw,h,len(Q.unmark(u)),None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    assert not Q.val(F,Q.mark((0,)*(1+max(n,k)))) and not Q.val(F,Q.mark((1,)*(1+max(n,k))))
    count+=1;bits+=len(z)
    print('n',n,'k',k,'first match/fallback',stage(n,k),'padding',delay(n,k),'actual elapsed',m.t,'Q bits',len(z))
print('literal fixed finite-calibration code bits',len(E),'Q packets',count,'bits',bits)
# Abstract actual staged selector schedule for the distinct-count escape: any
# first floor(log2 n) outputs exclude at most that many values.
checks=0
for n in range(2,102):
    s=n.bit_length()-1
    for variant in range(4):
        seen={(variant+i*i)% (n+1) for i in range(1,s+1)}
        missing=next(k for k in range(n+1) if k not in seen)
        assert 0<=missing<=n and missing not in seen
        # all first s stages paid if none matches; lower n^s
        assert sum(n**i for i in range(1,s+1))>=n**s
        checks+=1
print('bounded-index escape controls',checks)
