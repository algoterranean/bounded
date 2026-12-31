"""Actual historical raw support and physically paid cap/Q controls.
Finite delayed-positive native fixture, not integrated O or a hardness proof.
"""
from pathlib import Path
from itertools import combinations,product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def cap(b,d,t):
    assert b>=2 and d>=0 and t>=1
    v=1
    for _ in range(min(d,t.bit_length()+1)):
        v=min(t,b*v)
        if v==t:break
    return v

def paid(d,X):
    return d>=1 and cap(2,d,len(X)+1)==len(X)

def actual_names(F):
    ts=[Q.val(F[i:i+3]) for i in range(0,len(F),3)]
    i=0; V=set()
    while i<len(ts):
        assert ts[i]==0
        i+=1
        while ts[i]!=1:
            assert ts[i] in (2,3)
            i+=1;j=i
            while ts[i]==4:i+=1
            assert i>j and ts[i]==5
            V.add(i-j-1);i+=1
        i+=1
    return sorted(V)

fixtures=vals=lift=0
for k in range(1,5):
    for vs in combinations(range(8),k):
        # Repeated names, signs, gaps in assignment width all retained.
        clauses=[[(j,bool((i+1)%2))] for i,j in enumerate(vs)]
        clauses += [[(vs[-1],True),(vs[-1],False)]]
        F=N.encode_formula(clauses)
        ns=actual_names(F);assert ns==list(vs)
        m=len(ns);n=len(F)
        assert 3*sum(j+1 for j in ns)<=n
        assert 3*m*(m+1)<=2*n
        fixtures+=1
        found=0
        for aa in product((0,1),repeat=m):
            w=[0]*(max(ns)+1)
            for j,v in zip(ns,aa):w[j]=v
            literal_sat=all(any(w[j]==b for j,b in c)for c in clauses)
            actual=N.raw_verify(F,w)
            assert literal_sat==actual
            vals+=1
            if actual:found+=1;lift+=1
        assert found==1
print('actual unary raw distinct-support fixtures/Val/lifts',fixtures,vals,lift)

# A real fixed delay-25 five-work code on one lawful positive input.
# No claim that this unconditional-YES fixture decides SAT.
q=25
rows=tuple(N.Row(s+1,(0,)*5+(1,)*6)
           for s in range(q) for _ in range(972))
E=N.serialize(rows,q,5);p=N.parse(E,5);assert p is not None
F=N.encode_formula([[(0,True)]])
w=(1,);assert N.raw_verify(F,w)
def sim(limit):
    M=N.Machine(F,5,q,lambda s,a,W:p[1][N.scan_index(s,a,W)])
    H=[Q.snap(M)]
    while M.s<q and M.t<limit:M.step();H.append(Q.snap(M))
    return M,H

all_paid=all_invalid=ok=late=0
for d in range(1,5):
    X=bytes(1<<d);assert paid(d,X);all_paid+=1
    for Y in (X[:-1],X+b'\x00'):
        assert not paid(d,Y);all_invalid+=1
    lim=(len(F)+2)**d
    M,H=sim(lim)
    Mfull,Hfull=sim(q);assert Mfull.s==q and Mfull.t==q
    full_trace=Q.pack(E,F,Hfull)
    assert Q.check_trace(E,Q.mark(F),q,full_trace,True,p)
    if M.s==q:
        rec=Q.build(E,F,H,d,w)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(w),rec,p)
        assert M.t<=lim;ok+=1
    else:
        assert q>lim and cap(len(F)+2,d,q)<q
        # Explicit honest trace exists but no matching timely clipped table.
        v=1;bad_clock=bytearray(Q.hot(q+1,v))
        for _ in range(d):
            v=min(q,(len(F)+2)*v);bad_clock.extend(Q.hot(q+1,v))
        bad_clock.append(1)
        assert not Q.check_clock(len(F),q,d,bad_clock)
        late+=1
# Guard avoids processing astronomical binary degree in length output.
assert not paid(2**100,b'xyz')
print('actual paid base guards valid/reject',all_paid,all_invalid+1)
print('actual first YES Q timely / honest late trace wrong clock',ok,late,'state count',q,'raw/code bits',len(F),len(E))
