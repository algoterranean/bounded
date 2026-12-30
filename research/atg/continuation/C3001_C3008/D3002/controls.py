"""Finite truth-recurrence advice test and native ignored first-query family."""
from itertools import product
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
# A finite closed-QBF game table: prefix of 0..3 quantifiers,
# matrix an explicitly given truth table. Each child substitutes one bit.
def children(key):
    prefix,table=key
    if not prefix:return ()
    return ((prefix[1:],table[:len(table)//2]),(prefix[1:],table[len(table)//2:]))
def combine(key,vals):
    p,t=key
    return bool(t[0]) if not p else (any(vals) if p[0] else all(vals))
keys=[]
for n in range(4):
    for p in product((0,1),repeat=n):
        for t in product((0,1),repeat=1<<n):keys.append((p,t))
truth={}
for k in keys:truth[k]=combine(k,[truth[c] for c in children(k)])
assert all(truth[k]==combine(k,[truth[c] for c in children(k)]) for k in keys)
# Any single altered cell is detected by its own local recurrence,
# as its children are strictly smaller and unchanged.
for k in keys:
    bad=dict(truth);bad[k]=not bad[k]
    assert bad[k]!=combine(k,[bad[c] for c in children(k)])
print('closed game truth entries',len(keys),'single-cell bad advice rejects',len(keys))
# One constant legal genuine SAT challenge, enclosing e_x varies only
# by known toy parity status and unreachable payload data, not formula.
F=N.encode_formula([[(0,True)]])
w=(1,);assert N.raw_verify(F,w)
passes=rejects=0
for n in range(4):
    for x in product((0,1),repeat=n):
        q=1+n;sign=sum(x)%2==0;rows=[]
        for s in range(q):
            if s==0:row=N.Row(q if sign else q+1,(0,)*5+(1,)*6)
            else:row=N.Row(q+1,(x[s-1],)+(0,)*4+(1,)*6)
            rows.extend([row]*N.SCAN_D)
        E=N.serialize(rows,q,5);p=N.parse(E,5);assert p
        assert tuple(p[1][N.scan_index(s,0,(0,)*5)].actions[0] for s in range(1,q))==x
        M=N.Machine(F,5,q,lambda st,a,v:p[1][N.scan_index(st,a,v)])
        hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
        r=Q.build(E,F,hist,1,w) if sign else Q.build(E,F,hist,1)
        ok=Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(w),r,p)
        assert ok==sign
        passes+=int(ok);rejects+=int(not ok)
print('fixed first-query native toy code payloads',passes+rejects,'genuine YES pass',passes,'genuine false NO rejects',rejects)
