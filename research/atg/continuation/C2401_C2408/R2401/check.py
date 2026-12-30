"""Canonical actual Nguyen NUMONES string, physical native trace/terminal controls.
No complexity separation is tested: parity here is a known TC0 calibration.
"""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P

def pair(i,r):
    return (i+r)*(i+r+1)+2*r
def canon_numones(X,h):
    cs=[0]
    for i in range(h):cs.append(cs[-1]+(X[i] if i<len(X) else 0))
    last=pair(h,cs[h]);Y=bytearray(last+1)
    for i,c in enumerate(cs):Y[pair(i,c)]=1
    assert Y[-1]
    return Y,cs
def seqread(Y,i):
    # Literal archival SeqRead: least indexed mark < |Y|, default |Y|.
    for r in range(len(Y)):
        k=pair(i,r)
        if k<len(Y) and Y[k]:return r
    return len(Y)
def check_numones(X,h,Y):
    if seqread(Y,0)!=0:return False
    for i in range(h):
        u,v=seqread(Y,i),seqread(Y,i+1)
        if v!=u+(X[i] if i<len(X) else 0):return False
    return True
checked=rows=padding=0
for n in range(7):
    for X in product((0,1),repeat=n):
        for h in range(n+3):
            Y,cs=canon_numones(X,h)
            assert len(Y)<=4*h*h+4*h+1 and check_numones(X,h,Y)
            assert [seqread(Y,i) for i in range(h+1)]==cs
            assert all(c<=i and c<len(Y) for i,c in enumerate(cs))
            assert seqread(Y,h+1)==len(Y)
            checked+=1;rows+=h+1;padding+=int(h>n)
print('actual canonical NUMONES words',checked,'sequence rows',rows,'h beyond input',padding)
keys={}
for i,r in product(range(32),repeat=2):
    k=pair(i,r);assert k not in keys;keys[k]=(i,r)
print('Nguyen coordinate injectivity checks',len(keys))
# Physical q=2 parity decider only: input left marker then raw bits, terminal at right marker.
q=2;rows0=[]
for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
    if a==0:d=s;move=2
    elif a==3:d=q if s else q+1;move=1
    else:d=s^(a-1);move=2
    rows0.append(N.Row(d,(0,)*5+(move,)+(1,)*5))
rows0=tuple(rows0);E=N.serialize(rows0,q,5);ep=N.parse(E,5);assert ep==(q,rows0)
def actual(x):
    M=N.Machine(x,5,q,lambda s,a,w:rows0[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    while M.s<q:M.step();rows.append(P.snap(M))
    assert M.t==len(x)+2
    z=P.pack(E,x,rows)
    assert P.check_trace(E,Q.mark(x),M.t,z,M.s==q,ep)
    return z,M.t,(M.s==q)
packets=bits=queries=0
for n in range(5):
    for x in product((0,1),repeat=n):
        z,T,yes=actual(x);assert yes==bool(sum(x)%2)
        F=Q.mark(x);packets+=1;bits+=len(z)
        # wrong terminal sign mutation at known rectangular final-row coordinate
        bad=bytearray(z);off=(q+2)*N.width(q)+T*(q+2+n+2+15*(T+1))
        bad[off+q],bad[off+q+1]=bad[off+q+1],bad[off+q]
        assert not P.check_trace(E,F,T,bad,True,ep)
        assert not P.check_trace(E,F,T,bad,False,ep)
        good_yes=False;covered=False
        for a,b in product(range(T+1),repeat=2):
            proposed=z if (a==0 and b==T or a==T and b==0) else bad
            cy=P.check_trace(E,F,T,proposed,True,ep)
            cn=P.check_trace(E,F,T,proposed,False,ep)
            assert not(cy and cn)
            covered|=cy or cn;good_yes|=cy;queries+=1
        assert covered and good_yes==yes
print('actual physical terminal traces',packets,'bits',bits,'bounded numeric-advice checks',queries)
