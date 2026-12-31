"""Native state13→67 signed-unit wrapper budget controls.
Each round regenerates a prepared state13 fixture, not a claim of executing
the source core or the return/emit phase. Prefix lengths use the preceding
actual unit bits. Sum accounts for wrapper segments only.
"""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3479)
families=rounds=steps=retained=payload=terminal_steps=0
for q in (1,2,3):
    E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    for mx in range(1,16):
        F=tuple(rng.randrange(2) for _ in range(rng.randrange(20)))
        U=tuple(rng.randrange(2) for _ in range(rng.randrange(45)))
        k0=len(U); Ucap=3*mx+12; Qcap=k0+mx*Ucap
        Wcap=2*mx+2*Qcap+9*mx+35
        cumulative=0; out=[]
        for r in range(mx):
            c=r+1;k=len(U);base=mx+2
            B=tuple(b for tok in [0,3]+[4]*c+[5,1] for b in N.bits(tok,3))
            assert len(B)==3*c+12
            M=N.Machine(F,2,T.q,T.decode_literal)
            M.s=13;M.h=len(F)+1;M.head=[0,mx+1];M.out=out[:]
            M.tapes[1]={0:2,**{j:1 for j in range(r+1,mx+1)},mx+1:2,base+k:2,**{base+j:1 for j,b in enumerate(U)if b}}
            assert k<=k0+r*Ucap and cumulative<=r*Wcap
            while M.s!=67:
                M.step(); assert M.out==out and M.h==len(F)+1
                assert M.t<=Wcap
            assert M.t==2*mx+2*k+9*c+35
            assert M.head==[0,mx+1]
            assert M.tapes[1][base+k+len(B)]==2
            assert tuple(M.tapes[1].get(base+j,0)for j in range(k+len(B)))==U+B
            assert base+k+len(B)<=mx+2+Qcap
            cumulative+=M.t
            assert cumulative<=(r+1)*Wcap
            # Model only bit-length maintenance for an independently
            # prepared next frame. Positive sign uses same width.
            sign=rng.randrange(2)
            U=U+B
            if sign: U=U[:k+5]+(0,)+U[k+6:]
            out.append(sign)
            assert len(U)<=k0+(r+1)*Ucap
            rounds+=1;steps+=M.t;retained+=r;payload+=len(U)
        # Actual terminal metadata walk at the next prepared state13.
        M=N.Machine(F,2,T.q,T.decode_literal)
        M.s=13;M.h=len(F)+1;M.head=[0,mx+1];M.out=out[:]
        M.tapes[1]={0:2,mx+1:2,mx+2+len(U):2,**{mx+2+j:1 for j,b in enumerate(U)if b}}
        while M.s!=T.q:
            M.step()
            assert M.out==out and M.h==len(F)+1
            assert M.t<=2*mx+3
        assert M.t==2*mx+3
        terminal_steps+=M.t
        assert cumulative+M.t<=mx*Wcap+2*mx+3
        families+=1
print('native prepared round families',families,'physical wrapper calls',rounds,'wrapper elapsed',steps,'retained old output bits',retained,'checked complete query bits',payload,'actual terminal metadata moves',terminal_steps)
