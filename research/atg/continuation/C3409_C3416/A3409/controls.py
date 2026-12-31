"""Exact native token macro elapsed and width-sweep marker checks."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3409);seqs=tokens=stroke=other=back=finish=steps=0
for q in (1,2,3):
    E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    words=[[],[4],[4,4,2,4],list(range(8)),[4]*15,[4,4,5]*7]
    words += [[rng.randrange(8) for _ in range(rng.randrange(30))] for _ in range(40)]
    for word in words:
        F=tuple(x for tok in word for x in N.bits(tok,3));M=N.Machine(F,2,T.q,T.decode_literal);M.step()
        mx=run=0
        assert (M.s,M.h,M.head)==(1,1,[0,1])
        for l,tok in enumerate(word):
            oldt=M.t;oldrun=run
            assert M.s==1 and M.h==3*l+1 and M.head==[0,run+1]
            M.step();M.step();M.step()
            if tok==4:
                run+=1;mx=max(mx,run);stroke+=1
                assert M.t-oldt==3 and M.s==1
            else:
                assert M.s==8 and M.head[1]==run
                for _ in range(run):
                    assert M.s==8 and M.head[1]>0;M.step();back+=1
                assert M.s==8 and M.head[1]==0
                M.step();run=0;other+=1
                assert M.s==1 and M.t-oldt==oldrun+4
            assert M.h==3*l+4 and M.head==[0,run+1]
            assert not any(M.tapes[0].values()) and not M.out
            assert {p:x for p,x in M.tapes[1].items() if x}=={0:2,**{p:1 for p in range(1,mx+1)}}
            tokens+=1;steps+=M.t-oldt
        oldt=M.t;d=mx-run
        M.step();assert M.s==9
        for _ in range(d):
            assert M.s==9;M.step()
        assert M.s==9 and M.head[1]==mx+1
        M.step();assert M.s==10 and M.head==[0,mx+2] and M.h==len(F)+1 and not M.out
        assert M.t-oldt==d+2
        assert {p:x for p,x in M.tapes[1].items() if x}=={0:2,**{p:1 for p in range(1,mx+1)},mx+1:2}
        steps+=M.t-oldt;finish+=1;seqs+=1
print('actual exact token macros',tokens,'stroke',stroke,'other',other,'rewind slots',back,'end marker suffixes',finish,'input sequences',seqs,'physical macro steps',steps)
