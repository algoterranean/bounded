"""Independent actual prepared state24→13 return and elapsed controls."""
from pathlib import Path
from itertools import product
from random import Random
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3479)
calls=steps=oldbits=querybits=0
for q in (1,2,3):
    E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I);row=lru_cache(None)(T.decode_literal)
    for c in range(1,25):
        mx=c+rng.randrange(12);F=(0,1,0);U=tuple(rng.randrange(2) for _ in range(rng.randrange(160)));k=len(U)
        B=tuple(b for tok in [0,3]+[4]*c+[5,1]for b in N.bits(tok,3))
        U0=U+B; base=mx+2; out=[rng.randrange(2)for _ in range(c-1)]
        M=N.Machine(F,2,T.q,row);M.s=24;M.h=len(F)+1;M.head=[0,mx+1];M.out=out[:]
        M.tapes[1]={0:2,**{j:1 for j in range(c+1,mx+1)},mx+1:2,base+len(U0):2,**{base+j:1 for j,b in enumerate(U0) if b}}
        while M.s!=13:
            M.step();assert M.out[:len(out)]==out
            assert M.t<=2*k+6*c+33
        assert M.t==2*k+6*c+33,(k,c,M.t)
        assert M.out==out+[1] and M.h==len(F)+1 and M.head==[0,mx+1]
        U1=U0[:k+5]+(0,)+U0[k+6:]
        assert tuple(M.tapes[1].get(base+j,0) for j in range(len(U1)))==U1
        assert M.tapes[1][base+len(U1)]==2
        calls+=1;steps+=M.t;oldbits+=len(out);querybits+=len(U1)
print('actual prepared positive return calls',calls,'elapsed',steps,'old output bits',oldbits,'exact query bits',querybits)
