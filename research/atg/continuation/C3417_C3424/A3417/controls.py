"""Actual internally paid width scan, prefix maxima and numeric quadratic horizon."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3417); seq=prefix=steps=legal=0;max_horizon=0
for q in (1,2,3):
    E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    words=[[],[4],[4,4,2,4],list(range(8)),[4]*40,[4,4,5]*10]
    words += [[rng.randrange(8) for _ in range(rng.randrange(40))] for _ in range(40)]
    for maxvar in range(1,9):
        F=N.encode_formula([[(maxvar-1,False),(0,True)],[(0,False)]])
        toks=[int(''.join(map(str,F[i:i+3])),2)for i in range(0,len(F),3)]
        assert max(map(len,''.join('1' if x==4 else '0' for x in toks).split('0')))==maxvar
        words.append(toks);legal+=1
    for word in words:
        F=tuple(x for tok in word for x in N.bits(tok,3));m=len(word);B=m+4;horizon=1+(m+1)*B
        M=N.Machine(F,2,T.q,T.decode_literal);M.step();max_horizon=max(max_horizon,horizon)
        run=mx=0
        for k in range(m+1):
            assert M.s==1 and M.h==3*k+1 and M.head==[0,run+1] and not M.out
            raw=''.join('1' if x==4 else '0'for x in word[:k]);assert run==len(raw)-len(raw.rstrip('1')) and mx==max(map(len,raw.split('0')))
            assert M.t<=1+k*B and 0<=run<=mx<=k
            assert {p:x for p,x in M.tapes[1].items()if x}=={0:2,**{p:1 for p in range(1,mx+1)}}
            prefix+=1
            if k==m:break
            M.step();M.step();M.step()
            if word[k]==4:run+=1;mx=max(mx,run)
            else:
                for _ in range(run+1):M.step()
                run=0
        for _ in range(mx-run+2):M.step()
        assert M.s==10 and M.h==3*m+1 and M.head==[0,mx+2] and not M.out and M.t<=horizon
        assert {p:x for p,x in M.tapes[1].items()if x}=={0:2,**{p:1 for p in range(1,mx+1)},mx+1:2}
        seq+=1;steps+=M.t
print('actual width bound input sequences',seq,'prefix semantic/horizon checks',prefix,'legal max-variable examples',legal,'total physical elapsed',steps,'max paid horizon',max_horizon)
