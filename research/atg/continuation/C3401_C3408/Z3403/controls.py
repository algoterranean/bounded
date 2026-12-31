"""Literal marked two-work search-grid initialization, geometry against native records."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
cases=bits=0
for q in (1,2,3,8):
    E=N.serialize([N.Row(q,(0,0,1,1,1,0))]*(36*q),q,2)
    C=N.parse(E,2);assert C is not None
    for F in ((),(0,),(1,),N.encode_formula([[(0,True)]])):
        for T in (0,1,2,5):
            n=len(F); z=T+1; h=q+2+n+2; c=h+2*z; o=c+4*z; d=o+2*z
            # Exact literal f and rank header from physical row-grid geometry.
            rank=tuple(x for j in range(q+2) for x in Q.be(j,N.width(q)))
            hot={0,q+2,h,h+z,o}
            row=tuple(int(j in hot) for j in range(d))
            W=rank+row*(T+1)+(1,)
            M=N.Machine(F,2,q,lambda s,a,w:C[1][N.scan_index(s,a,w)])
            expected=tuple(Q.hot(q+2,M.s))+tuple(Q.hot(n+2,M.h))
            for j in M.head:expected+=tuple(Q.hot(z,j))
            for tape in M.tapes:
                for j in range(z):expected+=tuple(Q.be(tape.get(j,0),2))
            expected+=tuple(Q.hot(z,len(M.out)))+tuple(M.out)+(0,)*(z-len(M.out))
            assert row==expected and W[:len(rank)]==rank and W[-1]
            assert len(W)==len(rank)+(T+1)*d+1
            assert not any(row[c:o]) and not any(row[o+z:])
            assert row[h:h+z]==tuple(Q.hot(z,0))==row[h+z:c]
            cases+=1;bits+=len(W)
print("actual native initial search grids / complete physical marked bits",cases,bits)
