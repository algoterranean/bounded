"""Actual raw split repair: literal native finite lookup, not a quine compiler."""
from pathlib import Path
from itertools import product
import sys
D=Path(__file__).resolve().parents[2];sys.path.insert(0,str(D/'C2009_C2016/G2012'))
import outer as O
N=O.N;P=O.P
def raw(C):return tuple(N.encode_formula(C))
def restrict(C,v,b):
    return [list((i,s)for i,s in c if i!=v)for c in C if (v,b) not in c]
def sat(C):
    F=raw(C);w=max((v for c in C for v,s in c),default=-1)+1
    return any(N.raw_verify(F,a)for a in product((0,1),repeat=w))
def compile(keys):
    # state 0 starts at left boundary, other states carry exact prefix.
    pref=sorted({()}|{x[:i]for x in keys for i in range(len(x)+1)},key=lambda x:(len(x),x))
    ix={x:i+1 for i,x in enumerate(pref)};q=len(pref)+1
    def nextstate(j,a):
        if j==0:return (ix[()],2)if a==0 else(q+1,1)
        p=pref[j-1]
        if a==3:return(q if p in keys else q+1,1)
        if a in (1,2) and p+(a-1,) in ix:return(ix[p+(a-1,)],2)
        return(q+1,1)
    rows=[N.Row(nextstate(j,a)[0],(0,)*5+(nextstate(j,a)[1],)+(1,)*5)
          for j in range(q) for a in range(4)for _ in product(range(3),repeat=5)]
    return q,rows,N.serialize(rows,q,5)
total=0; mx=0; qchecks=0
for C in [[[(0,1),(1,1)]],[[(0,0)],[(0,1)]],[[(0,1),(1,1)],[(1,0)]]]:
    Cs=[C,restrict(C,0,0),restrict(C,0,1)];Fs=list(map(raw,Cs)); truth=list(map(sat,Cs))
    assert truth[0]==(truth[1]or truth[2])
    for cut in (6,len(Fs[0])):
        small=[len(F)<=cut for F in Fs];sign=[t if s else False for s,t in zip(small,truth)]
        if not small[0]:sign[0]=sign[1]or sign[2]
        assert sign[0]==(sign[1]or sign[2])
        assert all(not s or a==b for s,a,b in zip(small,sign,truth))
        q,rows,E=compile({F for F,b in zip(Fs,sign)if b});mx=max(mx,len(E))
        for Cj,F,b in zip(Cs,Fs,sign):
            M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);H=[P.snap(M)]
            while M.s<q:M.step();H.append(P.snap(M))
            assert (M.s==q)==b and M.t<=(len(F)+2)**2;total+=1
            w=max((v for c in Cj for v,s in c),default=-1)+1
            for a in product((0,1),repeat=w):
                val=N.raw_verify(F,a);z=O.packet(P.build(E,F,H,2,a))
                assert O.qcheck(E,O.mark((1,1)),O.mark(F),O.mark(a),z,(q,rows))==(val if b else not val)
                qchecks+=1
print("native repaired literal sign runs",total,"old Q checks",qchecks,"max code bits",mx)
