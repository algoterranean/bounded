"""Actual raw grammar, width cap and complete physical W_e width entry/exit."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3427)
cases=blocks=literals=steps=widthreject=zero=0
for q in (1,2,3):
    E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    for cap in range(18):
        O=tuple(rng.randrange(2) for _ in range(cap+1))
        clauses=[[(cap,bool(O[cap]))]]
        for _ in range(1+rng.randrange(4)):
            j=rng.randrange(cap+1)
            clauses.append([(j,bool(O[j]))]+[(rng.randrange(cap+1),bool(rng.randrange(2))) for _ in range(rng.randrange(6))])
        F=N.encode_formula(clauses);assert N.raw_verify(F,O)
        assert not N.raw_verify(F,O[:-1]) and not N.raw_verify(F,O+(0,))
        widthreject+=2
        toks=[int(''.join(map(str,F[i:i+3])),2) for i in range(0,len(F),3)]
        i=0;owners={};maxname=-1
        while i<len(toks):
            assert toks[i]==0;i+=1
            while toks[i]!=1:
                assert toks[i] in (2,3);start=i+1;i+=1
                while toks[i]==4:i+=1
                assert i>start and toks[i]==5
                name=i-start-1;maxname=max(maxname,name);literals+=1
                for j in range(start,i):owners[j]=(start,i,name)
                i+=1
            i+=1
        assert maxname==cap
        maxblock=0
        for s in range(len(toks)):
            if toks[s]!=4:continue
            start,end,name=owners[s]
            assert start<=s<end and toks[end]==5
            l=0
            while s+l<len(toks) and toks[s+l]==4:
                l+=1;blocks+=1
                assert s+l<=end and l<=name+1<=cap+1
            maxblock=max(maxblock,l)
        assert maxblock==cap+1
        m=len(toks);horizon=1+(m+1)*(m+4)
        M=N.Machine(F,2,T.q,T.decode_literal)
        while M.s!=10 and M.t<horizon:
            assert M.s<T.q;M.step()
        assert M.s==10 and M.h==3*m+1 and M.head==[0,cap+3] and not M.out
        assert {p:x for p,x in M.tapes[1].items()if x}=={0:2,**{p:1 for p in range(1,cap+2)},cap+2:2}
        assert not any(M.tapes[0].values())
        cases+=1;steps+=M.t
    # Empty raw and empty-clause grammatical streams have no variable
    # name and physical width zero. Native raw_verify has its own
    # empty-raw special case; do not identify it with global verifier.
    for C in ([],[[]],[[],[]]):
        F=N.encode_formula(C)
        assert all(x in (0,1) for x in [int(''.join(map(str,F[i:i+3])),2) for i in range(0,len(F),3)])
        assert N.raw_verify(F,())==(not C)
        m=len(F)//3;horizon=1+(m+1)*(m+4)
        M=N.Machine(F,2,T.q,T.decode_literal)
        while M.s!=10 and M.t<horizon:M.step()
        assert M.s==10 and M.h==3*m+1 and M.head==[0,2] and not M.out
        assert {p:x for p,x in M.tapes[1].items()if x}=={0:2,1:2}
        assert not any(M.tapes[0].values())
        zero+=1
print('legal raw formulas / exact physical width exits',cases,'actual literals',literals,
      'all nonempty stroke subblocks',blocks,'wrong-width Val rejects',widthreject,'physical elapsed steps',steps,'zero-name width exits',zero)
