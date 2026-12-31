"""Actual wrapper input-back, copy and query rewind, no source call needed."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3425);cases=steps=bits=0
for q in (1,2,3):
    E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    words=[[],[4],[0,1],[4]*20,list(range(8))]+[[rng.randrange(8) for _ in range(rng.randrange(30))]for _ in range(20)]
    for word in words:
        F=tuple(x for tok in word for x in N.bits(tok,3));n=len(F)
        mx=max(map(len,''.join('1' if x==4 else '0' for x in word).split('0')))
        M=N.Machine(F,2,T.q,T.decode_literal)
        while M.s!=10:M.step()
        t=M.t;u=mx+2
        for i in range(n+2):
            assert M.s==10 and M.h==n+1-i and M.head==[0,u]
            M.step()
        assert M.s==11 and M.h==1 and M.head==[0,u] and M.t==t+n+2
        for k in range(n+1):
            assert M.s==11 and M.h==k+1 and M.head==[0,u+k]
            expected={0:2,**{p:1 for p in range(1,mx+1)},mx+1:2}
            expected.update({u+i:1 for i in range(k) if F[i]})
            assert {p:x for p,x in M.tapes[1].items() if x}==expected
            bits+=1;M.step()
        assert M.s==12 and M.h==n+1 and M.head==[0,u+n-1]
        expected[u+n]=2
        for i in range(n+1):
            assert M.s==12 and M.h==n+1 and M.head==[0,u+n-1-i]
            assert {p:x for p,x in M.tapes[1].items()if x}==expected
            M.step()
        assert M.s==13 and M.h==n+1 and M.head==[0,mx+1] and M.t==t+3*n+4 and not M.out
        assert not any(M.tapes[0].values())
        cases+=1;steps+=M.t-t
print('actual full query setup fixtures',cases,'copy prefix checks',bits,'post-width physical steps',steps)
