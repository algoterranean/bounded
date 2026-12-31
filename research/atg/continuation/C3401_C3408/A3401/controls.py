"""Actual rectangular native bits and width-stage physical scan (no full search)."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3401)
checks=steps=strokes=rewinds=metadata=malformed=0
for q in (1,2,3):
    rows=[N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))]
    E=N.serialize(rows,q,5);K=I.IndexedKernel(E);K.START=I.START
    T=Rect(K,I)
    # All actual width state trit rows, independent of reachability.
    for s,a,w,v in product(range(1,10),range(4),range(3),range(3)):
        actual=T.decode_literal(s,a,(w,v));assert actual==T.row(s,a,(w,v));checks+=1
    words=[[],[4],[4,4,2,4],[2,4,4,4,5,0,4,1], [4]*12]
    words += [[rng.randrange(8) for _ in range(rng.randrange(20))]for _ in range(30)]
    for tokens in words:
        F=tuple(x for tok in tokens for x in N.bits(tok,3));M=N.Machine(F,2,T.q,T.decode_literal)
        M.step();assert M.s==1
        run=mx=0
        for k in range(10000):
            if M.s==10:break
            s=M.s;oldh=M.head[1];oldip=M.h
            sym=3 if M.h==len(F)+1 else (F[M.h-1]+1 if M.h else 0)
            if s==6 and sym==1:run+=1;mx=max(mx,run);strokes+=1
            elif 4<=s<=7 and sym in (1,2):run=0
            if s==8:rewinds+=1
            M.step();steps+=1
            assert not M.out and not any(M.tapes[0].values()) and M.head[0]==0
            nz={i:x for i,x in M.tapes[1].items() if x}
            expect={0:2,**{i:1 for i in range(1,mx+1)}}
            if M.s==10:expect[mx+1]=2
            assert nz==expect,(tokens,s,M.s,nz,expect)
            metadata+=1
            if M.s==1 and s==6 and sym==1:
                assert M.head[1]==oldh+1 and M.h==oldip+1
        else:raise AssertionError('width did not terminate')
        assert M.s==10 and M.head[1]==mx+2 and M.h==len(F)+1
        assert mx==max([len(z) for z in ''.join('1' if x==4 else '0' for x in tokens).split('0')],default=0)
    for F in [(1,), (1,0), (0,1,1,0)]:
        M=N.Machine(F,2,T.q,T.decode_literal)
        for _ in range(100):
            if M.s>=T.q:break
            M.step()
        assert M.s==T.q+1 and not M.out;malformed+=1
print('actual native width row bit decodes',checks,'physical steps',steps,'metadata controls',metadata,'stroke updates',strokes,'rewind steps',rewinds,'malformed rejects',malformed)
