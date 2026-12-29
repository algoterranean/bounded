"""Old NO becoming invalid after supplying an actual later native history."""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def keyF(x):
    # p_0 false; each known-bit step either equality or inequality.
    cnf=[[(0,0)]]
    for i,b in enumerate(x):
        # x=0: (not p_i or p_{i+1}) and (p_i or not p_{i+1})
        # x=1: (not p_i or not p_{i+1}) and (p_i or p_{i+1})
        cnf += [[(i,0),(i+1,1-b)],[(i,1),(i+1,b)]]
    return Q.mark(N.encode_formula(cnf))
def keyG(x):
    return Q.mark(N.encode_formula([[(0,1)],[(0,0)]]+[[(0,int(b))] for b in x]))
def pref(x):
    p=0;w=[0]
    for b in x:p^=b;w.append(p)
    return tuple(w)
# states start(0), first six bits (1..6), rewind(7), running parity 0/1(8,9)
q=10;rows=[]
for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
    d=q+1;writes=(0,)*5;im=1;hm=(1,)*5
    if s==0:
        d=1 if a==0 else q+1;im=2 if a==0 else 1
    elif 1<=s<=5:
        d=s+1 if a in (1,2) else q+1;im=2 if a in (1,2) else 1
    elif s==6:
        if a==1:d=7;im=0
        # NEG sign last bit=1 scanned a=2, immediate NO.
    elif s==7:
        d=8 if a==0 else 7;im=2 if a==0 else 0
    elif s in (8,9):
        if a in (1,2):
            new=(s-8)^(a-1);d=8+new;writes=(new,0,0,0,0);im=2;hm=(2,1,1,1,1)
        else:
            # At right marker write blank in next unused cell and halt NO.
            d=q+1
    rows.append(N.Row(d,writes+(im,)+hm))
rows=tuple(rows);E=N.serialize(rows,q,5);ep=N.parse(E,5);assert ep==(q,rows)
u=Q.mark((1,1))
def run(F):
    raw=tuple(Q.unmark(F));m=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    h=[P.snap(m)]
    while m.s<q:
        m.step();h.append(P.snap(m));assert m.t < len(raw)+30
    assert m.s==q+1
    return h
def pack(F,h):
    return Q.packet(P.build(E,Q.unmark(F),h,2,None))
def project(G,z,n):
    # Bounded terminal coordinate projection from the literal packed trace.
    rec=Q.decode(E,G,u,z,ep);assert rec is not None
    T=rec.t;raw=rec.trace;m=T+1
    stride=q+2+rec.n+2+15*m
    tape0=(q+2)*N.width(q)+T*stride+q+2+rec.n+2+5*m
    w=[0]
    for i in range(1,n+1):
        idx=15*(i+2)-1
        b=raw[tape0+2*idx:tape0+2*idx+2]
        assert b[0]==0
        w.append(1-b[1])
    return Q.mark(w)
packets=bits=valtests=projection=0
for n in range(1,5):
 for x in product((0,1),repeat=n):
    F,G=keyF(x),keyG(x)
    # exact raw offsets: initial 5-token clause, subsequent 4i+18 tokens.
    assert len(Q.unmark(F))==3*(5+sum(4*i+18 for i in range(n)))
    assert len(Q.unmark(G))==15*(n+2)
    y=Q.mark(pref(x));assert Q.val(F,y)
    # uniqueness verified on every correct-width word; G contradiction genuine.
    for w in product((0,1),repeat=n+1):
        assert bool(Q.val(F,Q.mark(w)))==(w==pref(x));valtests+=1
    for w in ((0,),(1,),()):assert not Q.val(G,Q.mark(w))
    first=run(F);last=run(G)
    assert len(first)-1==7
    zF,zG=pack(F,first),pack(G,last)
    assert Q.qcheck(E,u,F,bytearray(),zF,ep)
    assert Q.qcheck(E,u,G,bytearray(),zG,ep)
    assert all(not c for row in first for c in row[4])
    projected=project(G,zG,n);assert projected==y and Q.val(F,projected)
    assert not Q.qcheck(E,u,F,projected,zF,ep)
    # Supplying same actual F chronology again cannot cure the wrong NO.
    assert pack(F,run(F))==zF
    packets+=2;bits+=len(zF)+len(zG);projection+=len(projected)-1
print('one literal candidate code bits',len(E),'actual Q packets',packets,'bits',bits,
      'exact unique parity Val tests',valtests,'later supplied projected bits',projection,
      'all prior NO rejected after projection')
