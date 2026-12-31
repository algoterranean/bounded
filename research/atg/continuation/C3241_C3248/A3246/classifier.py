"""Native short-tag classifier fixture (parity-appending generator, easy range).
Actual old Q on literal preimage raw; no claimed general descent tag decoder."""
from itertools import product
from pathlib import Path
import sys
D=Path(__file__).resolve().parents[2];sys.path.insert(0,str(D/'C2009_C2016/G2012'))
import outer as O
N=O.N;P=O.P
def inrange(b):return sum(b[:-1])%2==b[-1]
def raw(b):
    C=[[(i,x)]for i,x in enumerate(b[:-1])]
    if not inrange(b):C.append([])
    return tuple(N.encode_formula(C))
short=list(product((0,1),repeat=2));long=list(product((0,1),repeat=3))
keys=[raw(b)for b in short if not inrange(b)]
pref=sorted({()}|{w[:i]for w in keys for i in range(len(w)+1)},key=lambda p:(len(p),p))
ix={p:i+1 for i,p in enumerate(pref)};q=len(pref)+1
def action(s,a):
    if s==0:return(ix[()],2)if a==0 else(q,1)
    p=pref[s-1]
    if a==3:return(q+1 if p in keys else q,1)
    if a in (1,2) and p+(a-1,) in ix:return(ix[p+(a-1,)],2)
    return(q,1)
rows=[N.Row(action(s,a)[0],(0,)*5+(action(s,a)[1],)+(1,)*5)
      for s in range(q)for a in range(4)for _ in product(range(3),repeat=5)]
E=N.serialize(rows,q,5);d=4;u=O.mark((1,)*d)
cnt=[0]*6
for b in short+long:
    F=raw(b);M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[P.snap(M)]
    while M.s<q:M.step();H.append(P.snap(M))
    sign=M.s==q;assert sign==(inrange(b) if len(b)==2 else True)
    assert M.t<=(len(F)+2)**d
    cnt[0]+=1
    okall=[]
    for a in product((0,1),repeat=len(b)-1):
        val=N.raw_verify(F,a);assert val==(inrange(b) and a==b[:-1])
        z=O.packet(P.build(E,F,H,d,a))
        ok=O.qcheck(E,u,O.mark(F),O.mark(a),z,(q,rows))
        assert ok==(val if sign else not val)
        cnt[1]+=1;okall.append(ok)
    assert any(okall)==(len(b)==2 or inrange(b))
    cnt[2]+=len(b)==2;cnt[3]+=len(b)>2 and inrange(b);cnt[4]+=not any(okall)
    if not any(okall):assert len(b)>2 and not inrange(b)
    cnt[5]+=M.t
print("actual native runs, literal Q checks, short passable tags, long positive passes, long outside failures, elapsed total",cnt)
