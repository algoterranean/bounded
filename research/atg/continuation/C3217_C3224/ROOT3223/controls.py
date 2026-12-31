"""Exact original raw restriction lengths and native fixed-clock faults."""
from pathlib import Path
from itertools import product
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'C2009_C2016/G2012'))
import outer as O
N=O.N
rng=Random(3223)

def raw(f): return tuple(N.encode_formula([list(c) for c in f]))
def variables(f): return sorted({v for c in f for v,b in c})
def restrict(f,v,b):
    return tuple(tuple((u,a) for u,a in c if u!=v) for c in f
                 if (v,b) not in c)
def children(f):
    v=variables(f)[0]
    return restrict(f,v,0),restrict(f,v,1)
def actual_truth(f):
    width=max(variables(f),default=-1)+1
    F=raw(f)
    return any(N.raw_verify(F,a) for a in product((0,1),repeat=width))
def machine(delay,yes):
    q=delay
    rows=[N.Row(s+1 if s+1<q else q if yes else q+1,(0,)*5+(1,)*6)
          for s in range(q)for _ in range(4*3**5)]
    E=N.serialize(rows,q,5)
    return E,q,rows
def alternating():
    q=5
    rows=[]
    for s in range(q):
        for a in range(4):
            if s==0: dest=1
            elif a==3: dest=q if s in (2,3) else q+1
            else: dest=1+s%4
            rows.extend([N.Row(dest,(0,)*5+(2,)+(1,)*5)]*(3**5))
    return N.serialize(rows,q,5),q,rows
def status(F,ep,k):
    E,q,rows=ep
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    while M.s<q and M.t<(len(F)+2)**k: M.step()
    return None if M.s<q else M.s==q

roots=[(),((),),(((0,1),),),(((0,0),),((0,1),)),(((0,0),(0,1)),)]
roots+= [tuple(tuple((rng.randrange(3),rng.randrange(2))for _ in range(rng.randrange(4)))
              for _ in range(rng.randrange(5))) for _ in range(35)]
cs=[0,0,0,0,0]
for root in roots:
    nodes=set()
    def visit(f):
        if f in nodes:return
        nodes.add(f)
        if not variables(f): return
        l,r=children(f)
        assert len(raw(l))<len(raw(f)) and len(raw(r))<len(raw(f))
        assert actual_truth(f)==(actual_truth(l) or actual_truth(r))
        cs[0]+=1
        visit(l); visit(r)
    visit(root)
    for ep in [machine(1,True),machine(1,False),machine(9,True),machine(9,False),alternating()]:
        k=1
        signs={f:status(raw(f),ep,k) for f in nodes}
        truths={f:actual_truth(f) for f in nodes}
        wrong={f for f in nodes if signs[f] is None or signs[f]!=truths[f]}
        bad=set()
        for f in nodes:
            if signs[f] is None:
                bad.add(f);cs[2]+=1;continue
            if not variables(f):
                if signs[f]!=truths[f]:bad.add(f);cs[3]+=1
                continue
            l,r=children(f)
            if signs[l] is not None and signs[r] is not None and signs[f]!=(signs[l] or signs[r]):
                bad.add(f);cs[4]+=1
        assert min((len(raw(f)) for f in bad),default=10**10)==min((len(raw(f)) for f in wrong),default=10**10)
        cs[1]+=1
print('actual restriction splits, exact min-fault horizons, timeout/leaf/split faults',cs)
