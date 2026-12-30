"""Literal old clock normalization/re-extension and actual degree-varying
finite-source replay on a fixed native counter and tautology grammar."""
from pathlib import Path
from dataclasses import replace
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
src=(B/'C2993_C3000/ROOT2999/controls.py').read_text()
# Actual prior native fixed 9-state machine, not a shadow state simulator.
exec(compile(src[:src.index('for m in range(5):')],'native2999','exec'),globals())

def min_degree(n,t):
    d=1;v=min(t,n+2)
    while v<t:
        d+=1;v=min(t,(n+2)*v)
    return d

def normalize(rec):
    assert Q.check_clock(rec.n,rec.t,rec.d,rec.clock)
    m=min_degree(rec.n,rec.t);w=rec.t+1
    assert m<=rec.d
    z=replace(rec,d=m,clock=bytearray(rec.clock[:(m+1)*w])+b'\x01')
    assert Q.check_clock(z.n,z.t,m,z.clock)
    return z

def extend(rec,d):
    assert rec==normalize(rec) and rec.d<=d
    clock=bytearray(rec.clock[:-1])+Q.hot(rec.t+1,rec.t)*(d-rec.d)+b'\x01'
    z=replace(rec,d=d,clock=clock)
    assert Q.check_clock(z.n,z.t,d,z.clock)
    return z

fixtures={};qs=clockrows=tracebits=0
for m in range(3):
    F=N.encode_formula([[(0,True),(0,False)]]*m)
    witness=() if m==0 else (True,)
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    while M.s<q:M.step();H.append(Q.snap(M))
    assert M.s==q and N.raw_verify(F,witness)
    k=min_degree(len(F),M.t)
    z=Q.build(E,F,H,k,witness)
    fixtures[m]=(F,witness,H,z)
    for d in range(k,k+8):
        Z=extend(z,d)
        direct=Q.build(E,F,H,d,witness)
        assert Z==direct and normalize(Z)==z
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(witness),Z,parsed)
        assert len(Z.clock)==(d+1)*(M.t+1)+1
        assert (len(Z.clock)-1)//(M.t+1)-1==d  # full raw clock reveals actual degree
        assert Z.trace==z.trace and Z.assignment==z.assignment
        qs+=1;clockrows+=d+1;tracebits+=len(Z.trace)

# Genuine finite-menu source can use degree differently at every stage and
# normalized prior actual receipt. It reads full old Q only via verified trim.
def ask(d,hist):
    n=len(hist)
    if n==0:return d%2
    if n==1:return (d%3+hist[-1].t)%3
    if n==2:return (d%5+hist[-1].t+hist[0].d)%3
    raise AssertionError
def replay(d):
    hist=[];normalized=[];out=[]
    for _ in range(3):
        m=ask(d,[normalize(z) for z in hist])
        F,w,H,z=fixtures[m]
        Z=extend(z,d)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(w),Z,parsed)
        hist.append(Z);normalized.append(normalize(Z));out.append(m)
    return out,normalized,hist
trials=[replay(d) for d in (30,60,90)]
assert all(t[:2]==trials[0][:2] for t in trials)
assert len({len(t[2][0].clock) for t in trials})==3
# Counterexample to arbitrary finite-menu normalization. These literal
# old raw query words depend on degree itself or degree decoded from receipt.
# No assertion this teacher wins; only syntactically admissible.
escape=[]
for d in range(30,41):
    raw=N.encode_formula([[(0,True),(0,False)]]*d)
    assert N.raw_verify(raw,(True,))
    F,w,H,z=fixtures[0]
    Z=extend(z,d)
    d1=(len(Z.clock)-1)//(Z.t+1)-1
    assert d1==d
    assert raw==N.encode_formula([[(0,True),(0,False)]]*d1)
    escape.append(tuple(raw))
assert len(set(escape))==len(escape)
print('actual clock min degrees',[z.d for _,_,_,z in fixtures.values()],
      'elapsed',[z.t for _,_,_,z in fixtures.values()],
      'exact extended old Q',qs,'actual physical clock rows',clockrows,'trace bits',tracebits)
print('cofinal sample degrees',[30,60,90],'fixed literal transcript',trials[0][0],
      'actual Q replay',9,'first full clock lengths',[len(t[2][0].clock)for t in trials],
      'degree-readback distinct actual queries',len(escape),'fixed native state count',q)
