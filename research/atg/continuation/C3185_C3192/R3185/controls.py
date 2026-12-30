"""Actual two-sign aliases and honest native Q existence check."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as O
N=O.N;P=O.P
q=7
rows=[N.Row(s+1 if s<6 else q if a==2 else q+1,
            (0,)*5+(2 if s<6 else 1,)+(1,)*5)
      for s in range(q) for a in range(4) for W in product(range(3),repeat=5)]
E=N.serialize(rows,q,5);ep=(q,rows);u=O.mark((1,))
headers=[tuple(N.encode_formula([[(0,1),(0,0)]])),
         tuple(N.encode_formula([[(0,0),(0,1)]]))]
assert len(headers[0])==len(headers[1]) and [h[5] for h in headers]==[0,1]
rng=Random(3185);cnfs=[[],[[]],[[(0,1)]],[[(0,0)]],[[(0,1)],[(0,0)]],[[(0,1),(0,0)]]]
for _ in range(36):
    cnfs.append([[ (rng.randrange(3),rng.randrange(2)) for _ in range(rng.randrange(4))]
                 for _ in range(rng.randrange(5))])
checks=0;liftchecks=0;physical=0;wins=0;neg=0;pos=0;maxpacket=0;two=0
for C in cnfs:
    F=tuple(N.encode_formula(C));v=max((a for D in C for a,b in D),default=-1)+1
    m=max(1,v);assign=list(product((0,1),repeat=m))
    valids=[w for w in assign if N.raw_verify(F,w[:v])]
    pos+=bool(valids);neg+=not valids
    packets=[]
    for b in (0,1):
        raw=headers[b]+F;Fm=O.mark(raw)
        for a in assign:
            assert N.raw_verify(raw,a)==N.raw_verify(F,a[:v]);liftchecks+=1
        M=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
        H=[P.snap(M)]
        while M.s<q:M.step();H.append(P.snap(M))
        assert M.s==(q if b else q+1) and M.t==7
        physical+=1
        recs=[O.packet(P.build(E,raw,H,1,a)) for a in assign]
        packets.append((Fm,recs))
        maxpacket=max(maxpacket,max(map(len,recs)))
        for a in assign+[()]:
            wa=O.mark(a)
            # Enumerate canonical complete physical receipts with every possible
            # width-sized assignment, not arbitrary malformed packet bytes.
            # Old physical first-terminal uniqueness/sign makes those complete.
            results=[O.qcheck(E,u,Fm,wa,z,ep) for z in recs];checks+=len(recs)
            valid=N.raw_verify(raw,a)
            assert any(results)==(bool(valids) if b else not valid)
            if not any(results):
                assert (not b)==bool(valids)
                if not b:assert valid
                wins+=1
        # complete-record corruption not a valid alternative YES/NO
        assert not O.qcheck(E,u,Fm,O.mark(()),recs[0][:-1],ep);checks+=1
    fno,zno=packets[0];fyes,zyes=packets[1]
    for z in zyes:
        # Actual first YES checker and outer packet extraction, not supplied
        # ambient SAT label. On pass copy its real marked assignment field.
        if O.qcheck(E,u,fyes,O.mark(()),z,ep):
            a=O.fields(z)[4]
            assert O.val(fyes,a) and O.val(fno,a)
            for r in zno:
                assert not O.qcheck(E,u,fno,a,r,ep);two+=1
        two+=1
print('two-round actual Q checks',two)
print('candidate states',q,'dense code bits',len(E),'elapsed',7,'header bits',len(headers[0]))
print('actual raw families',len(cnfs),'SAT/UNSAT',pos,neg,'actual physical histories',physical)
print('alias Val projections',liftchecks,'actual outer Q checks',checks,'winning branch/challenge pairs',wins,'max packet bits',maxpacket)
