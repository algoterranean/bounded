"""Exact local checks replay on the archived marked native ER proof."""
import sys
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
from native_prefix import Decode,parse_raw,check_er_native
raw=(base/'C2537_C2544/R2537/prefix4.raw.bits').read_bytes()
proof=(base/'C2537_C2544/R2537/prefix4.er.bits').read_bytes()
assert check_er_native(raw,proof)
db=parse_raw(raw)
n=max((abs(x) for c in db for x in c),default=0)
def idx(l):return 2*abs(l)+int(l>0)
def mask(c):return sum({1<<idx(x) for x in c})
def bit(c,j):return (c>>j)&1
def weak(a,c):return all(not bit(a,j) or bit(c,j) for j in range(a.bit_length()))
def taut(c):return any(bit(c,j) and bit(c,j^1) for j in range(c.bit_length()))
def range_guard(c,n):return all(not bit(c,j) or 2<=j<2*(n+1) for j in range(c.bit_length()))
def triple(c,a,b,d,s):
    if not all(0<=i<s for i in (a,b,d)):return False
    return all(bit(c,j)==(j in (a,b,d)) for j in range(c.bit_length()+s))
def ext(n,z,a,b,C,D,E,s):
    return z==n+1 and 2<=a<2*(n+1) and 2<=b<2*(n+1) and triple(C,2*z,a,a,s) and triple(D,2*z,b,b,s) and triple(E,2*z+1,a^1,b^1,s)
D=Decode(proof);count=D.nat();s=2*(n+count+2)
stats=[0]*4;negative=0
for C in db:assert range_guard(mask(C),n)
for _ in range(count):
    tag=D.nat();stats[tag]+=1
    if tag==0:
        z,a,b=D.nat(),D.lit(),D.lit()
        C,Dm,E=(frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b)))
        c,d,e=map(mask,(C,Dm,E))
        assert ext(n,z,idx(a),idx(b),c,d,e,s)
        assert not ext(n,z,idx(a),idx(b),c,d,e^1,s)
        assert not ext(n,z+1,idx(a),idx(b),c,d,e,s)
        assert not ext(n,z,0,idx(b),c,d,e,s)
        assert all(range_guard(m,z) for m in (c,d,e))
        negative+=3;db.extend((C,Dm,E));n=z
        continue
    if tag==1:
        C=D.clause();c=mask(C)
        assert taut(c) and not taut(0);negative+=1
    elif tag==2:
        i,j,p,C=D.nat(),D.nat(),D.lit(),D.clause();c=mask(C)
        assert (db[i]-{p})|(db[j]-{-p})==C
    elif tag==3:
        i,C=D.nat(),D.clause();c=mask(C)
        a=mask(db[i]);assert weak(a,c)
        if a:
            assert not weak(a,c&~(a&-a));negative+=1
    else:raise AssertionError(tag)
    assert range_guard(c,n) and not range_guard(c|1,n);negative+=1
    db.append(C)
term=D.nat();assert D.done() and not db[term]
print('extension,tautology,resolution,weakening',stats)
print('range/extension/weak/taut rejected mutations',negative,'terminal',term)
