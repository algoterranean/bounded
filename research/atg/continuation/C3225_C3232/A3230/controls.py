"""Actual Q continuation selector: all physical fields fixed, only assignment changes.
Finite Boolean circuit controls, not encoded EF proofs or hypothetical winning W."""
from pathlib import Path
from itertools import product
from random import Random
import sys
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C2009_C2016/G2012'))
import outer as O
N=O.N;P=O.P
q=1;rows=[N.Row(q,(0,)*5+(1,)*6)for _ in range(4*3**5)]
E=N.serialize(rows,q,5); ep=(q,rows); d=1;u=O.mark((1,))
def record(raw):
    M=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[P.snap(M)];M.step();H.append(P.snap(M));assert M.s==q
    return H
G=tuple(N.encode_formula([[(0,1)]]));HG=record(G)
good=O.packet(P.build(E,G,HG,d,(1,)));bad=O.packet(P.build(E,G,HG,d,(0,)))
rng=Random(3230)
counts=[0]*6
for v in (1,2,3,4):
    F=tuple(N.encode_formula([[(i,0),(i,1)]for i in range(v)]));HF=record(F)
    A=list(product((0,1),repeat=v))
    # Build actual evaluation circuits as lists of XOR/AND binary gates
    circuits=[[(0,0,1)],[(0,0,0)],[(0,1,0),(0,2,2)]]
    # indices 0..v-1 inputs, v,v+1 literal constants.
    circuits=[[],[(v,v+1,0)],[(v,v+1,1)]]+[
        [(rng.randrange(v+2+i),rng.randrange(v+2+i),rng.randrange(2))
          for i in range(rng.randrange(1,7))]for _ in range(12)]
    for circ in circuits:
        cover=[];truth=[]
        for a in A:
            Z=O.packet(P.build(E,F,HF,d,a))
            assert O.qcheck(E,u,O.mark(F),O.mark(()),Z,ep);counts[0]+=1
            vals=list(a)+[0,1]
            for x,y,op in circ:vals.append((vals[x]^vals[y])if op else(vals[x]&vals[y]))
            c=vals[-1];z=good if c else bad
            b=O.qcheck(E,u,O.mark(G),O.mark(()),z,ep)
            assert b==bool(c)
            counts[1]+=1;counts[2]+=not b;cover.append(b);truth.append(bool(c))
        assert all(cover)==all(truth)
        counts[3]+=1;counts[4]+=all(truth);counts[5]+=not all(truth)
print("actual passing prefix, continuation checks, false continuation cells, circuits, tautologies, nontautologies",counts)
