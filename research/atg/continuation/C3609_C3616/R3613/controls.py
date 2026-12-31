"""Exact historical raw Val/Q controls for the semantic cutoff wrapper.
No self-specialized native compiler is constructed by this fixture."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
forms=[[],[[]],[[(0,True)]],[[(0,False)]], [[(0,True)],[(0,False)]],
       [[(1,True)]], [[(0,False),(1,True)]]]
raw=[tuple(N.encode_formula(f))for f in forms]
width=[max((i for c in f for i,b in c),default=-1)+1 for f in forms]
W=[list(product((0,1),repeat=n))for n in width]
checks=hits=late=invalid=0
for i,F in enumerate(raw):
    for j,G in enumerate(raw):
        for w in W[j]:
            for cap,time in ((0,0),(0,1),(2,1),(2,2),(2,3)):
                hv=N.raw_verify(G,w);checks+=1
                yes=time<=cap and F==G and hv
                if F==G and hv:
                    if yes:hits+=1
                    else:assert time>cap;late+=1
                elif time<=cap:
                    assert not yes;invalid+=1
                if yes:assert N.raw_verify(F,w)
print('actual raw Val candidate cases',checks,'timely verified same-input YES',hits,
      'same-input false NO only late',late,'timely mismatch/invalid rejected',invalid)
# Actual historical terminal Q, using explicit finite fixture code for each sign.
# Not the self-specializing wrapper's literal table.
qc=fn=0
for i,F in enumerate(raw):
    sats=[w for w in W[i]if N.raw_verify(F,w)]
    for yes in (False,True):
        if yes and not sats:continue
        rows=tuple(N.Row(1 if yes else 2,w+(1,1,1,1,1,1))
                   for a in range(4)for w in product(range(3),repeat=5))
        E=N.serialize(rows,1,5);assert N.parse(E,5)==(1,rows)
        M=N.Machine(F,5,1,lambda s,a,w:rows[N.scan_index(s,a,w)])
        sn=[P.snap(M)];M.step();sn.append(P.snap(M))
        a=sats[0]if yes else None
        rec=P.build(E,F,sn,2,a)
        assert P.check_q(E,P.mark(F),P.mark((1,1)),bytearray(),rec,(1,rows)),(i,yes,F,rec);qc+=1
        if not yes and sats:
            assert not P.check_q(E,P.mark(F),P.mark((1,1)),P.mark(sats[0]),rec,(1,rows));fn+=1
print('actual baseline historical Q',qc,'actual witnessed false-NO challenges rejected',fn)
