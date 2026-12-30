"""Actual native local-three error list / greedy witness controls."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as O
N=O.N; P=O.P
q=7
rows=[N.Row(s+1 if s<6 else q if a==2 else q+1,
            (0,)*5+(2 if s<6 else 1,)+(1,)*5)
      for s in range(q) for a in range(4) for W in product(range(3),repeat=5)]
E=N.serialize(rows,q,5); ep=(q,rows); u=O.mark((1,))
rng=Random(3198)
counts=[0]*7
def tag(C,b):
    return tuple(N.encode_formula([[(0,1),(0,0)] if not b else [(0,0),(0,1)]]+C))
def width(C): return max((v for c in C for v,s in c),default=-1)+1
def sat(raw, w): return any(N.raw_verify(raw,a)for a in product((0,1),repeat=max(1,w)))
def signed(C,b):
    F=tag(C,b); M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[P.snap(M)]
    while M.s<q:M.step(); H.append(P.snap(M))
    assert M.s==(q if b else q+1) and M.t==7
    counts[0]+=1
    return F,H
def make(C,p,b):
    # Unit constraints retain literal original variable addresses.
    CC=C+[[(i,x)]for i,x in enumerate(p)]
    F,H=signed(CC,b); return F,H,b,p
def replay(C):
    v=width(C); s=lambda p: (sum((i+2)*x for i,x in enumerate(p))+len(C)+len(p))%3!=0
    top=make(C,(),True); cur=top
    while len(cur[3])<v:
        p=cur[3]; c0=make(C,p+(0,),s(p+(0,))); c1=make(C,p+(1,),s(p+(1,)))
        T=[sat(c[0],v)for c in (cur,c0,c1)]
        assert T[0]==(T[1] or T[2]); counts[1]+=1
        if c0[2]:cur=c0
        elif c1[2]:cur=c1
        else:
            assert any(c[2]!=t for c,t in zip((cur,c0,c1),T))
            counts[2]+=1
            # Actual Q-sign relation for all canonical assignments in each list member.
            for c,t in zip((cur,c0,c1),T):
                raw,H,b,_=c
                # If SAT, choose actual satisfying subject; NO Q must reject.
                for a in product((0,1),repeat=max(1,v)):
                    z=O.packet(P.build(E,raw,H,1,a)); val=N.raw_verify(raw,a)
                    assert O.qcheck(E,u,O.mark(raw),O.mark(a),z,ep)==(val if b else not val)
                    counts[3]+=1
            return
    p=cur[3] or (0,)
    truth=N.raw_verify(cur[0],p)
    assert truth==sat(cur[0],v)
    counts[4 if truth else 5]+=1
    raw,H,b,_=cur
    assert b
    z=O.packet(P.build(E,raw,H,1,p))
    assert O.qcheck(E,u,O.mark(raw),O.mark(()),z,ep)==truth
    counts[3]+=1
    if truth:assert N.raw_verify(top[0],p); counts[6]+=1

for C in [[],[[]],[[(0,1)]],[[(0,0)]],[[(0,1)],[(0,0)]]]+[
    [[(rng.randrange(3),rng.randrange(2))for _ in range(rng.randrange(4))]
      for _ in range(rng.randrange(5))]for _ in range(30)]:
    replay(C)
print("actual native terminal runs, restriction identities, triple errors, Q checks, valid leaves, false YES leaves, lifted witnesses",counts)
