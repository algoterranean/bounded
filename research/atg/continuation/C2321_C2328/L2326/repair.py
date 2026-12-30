"""Finite bounded-observation repair; genuine historical raw Val.
Physical controls use a literal compiled final portfolio, not a new
native compiler for the self-reconstructing generator.
"""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2297_C2304/L2302'))
import portfolio as P
Q=P.Q

def raw_key(w):return P.enc(tuple(((i,b),) for i,b in enumerate(w)))
def hit(A,F):return next((w for w in A if Q.val(F,Q.mark(w))),None)

def simulate(U,A,sigma,r,code=()):
    hist=[]; rows=[]; sign=0
    for i in range(r):
        F,w=U(code,i,tuple(hist))
        w=tuple(w); F=tuple(F)
        cand=hit(A,F)
        yes=int(cand is not None)
        hist.append((yes,cand,sigma[i]))
        rows.append((F,w,cand))
        sign=2*sign+yes
    return sign,tuple(rows)

def repair(U,sigmas,r,code=()):
    paths=list(product(sigmas,repeat=r)); A=[]; promotions=0; checked=0
    while True:
        old=[simulate(U,A,s,r,code) for s in paths]
        bad=next(((j,F,w) for j,(_,rows) in enumerate(old) for F,w,cand in rows
                  if cand is None and Q.val(F,Q.mark(w))),None)
        checked+=len(paths)
        if bad is None:return tuple(A),promotions,checked
        j,F,w=bad
        assert w not in A and Q.val(F,Q.mark(w))
        before=[v for v,_ in old]; A.append(w)
        after=[simulate(U,A,s,r,code)[0] for s in paths]
        assert all(a>=b for a,b in zip(after,before))
        assert after[j]>before[j]
        promotions+=1
        assert promotions<=len(paths)*(2**r-1)

def toy(code,i,hist):
    if i==0:return raw_key((0,0)),(1,0)
    s0=hist[0][2]; w0=(1,s0)
    if i==1:return raw_key(w0),(0,s0)
    s1=hist[1][2]
    if i==2:
        if not hist[0][0]:return raw_key((0,0)),(0,0)
        if not hist[1][0]:return raw_key(w0),w0
        w=(s1,1);return raw_key(w),(1-s1,1)
    assert i==3
    if not hist[1][0]:return raw_key(w0),w0
    if hist[2][0]:
        w=tuple(hist[2][1]);v=(1-w[0],w[1])
        return raw_key(v),v
    w=(s1,1);return raw_key(w),w

def actual(U,A,r):
    E,ep,u=P.compile_portfolio(A);hist=[];log=[]
    for i in range(r):
        F,w=U(E,i,tuple(hist));z,found,t=P.run_portfolio(E,ep,u,A,F)
        c=Q.decode(E,F,u,z,ep)
        yes=int(found is not None); assert int(c.yes)==yes
        assert c.t==t
        # Opaque signature extracted from actual historical record, not paid
        # by its magnitude. Actual packed t field is decoded and parity kept.
        sig=c.t%2
        if yes:assert tuple(Q.unmark(c.assignment))==tuple(found)
        ok=Q.qcheck(E,u,F,Q.mark(w),z,ep)
        hist.append((yes,found,sig)); log.append((yes,sig,ok,len(z),tuple(w),tuple(found) if found is not None else None))
    return tuple(log)
