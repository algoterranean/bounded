"""Actual original wrapper positive return: every reverse data cell and output."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I

def constant(sign):
    return N.serialize([N.Row(1 if sign else 2,tuple(w)+(1,)*6)
        for a,w in product(range(4),product(range(3),repeat=5))],1,5)
runs=returns=reverse_cells=sign_writes=emitted1=emitted0=payload_checks=prefix_checks=elapsed=steps=0
for ans in (False,True):
    E=constant(ans)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    row=lru_cache(None)(T.decode_literal)
    for cap in range(6):
        # Constant source is correct on every *actual queried child* for
        # these literal originals (all positive or all negative units).
        desired=int(not ans)
        F=N.encode_formula([[(j,bool(desired))] for j in range(cap+1)])
        mx=cap+1;base=mx+2;left=mx+1
        M=N.Machine(F,2,T.q,row)
        def payload():
            p=base;bits=[]
            while M.tapes[1].get(p,0)!=2:
                bits.append(M.tapes[1].get(p,0));p+=1
            return tuple(bits)
        while M.s<T.q:
            if M.s==13:
                Q=payload()
                expect=F+tuple(b for j,a in enumerate(M.out)for b in N.encode_formula([[(j,bool(a))]]))
                assert Q==expect
                for a in product((0,1),repeat=mx):
                    assert N.raw_verify(Q,a)==(N.raw_verify(F,a) and all(a[j]==x for j,x in enumerate(M.out)))
                    prefix_checks+=1
            if M.s==26:
                v=len(M.out);old=payload();prefix=tuple(M.out);t0=M.t
                Klen=len(old)-len(N.encode_formula([[(v,False)]]));L=Klen+5
                assert M.head[1]==left+L+1 and M.tapes[1][left+L+1]==1
                M.step()
                assert M.s==27 and M.head[1]==left+L and tuple(M.out)==prefix
                positive=old[:Klen]+N.encode_formula([[(v,True)]])
                assert payload()==positive
                sign_writes+=1
                for j in range(L):
                    assert M.s==27 and M.head[1]==left+L-j and tuple(M.out)==prefix
                    assert M.tapes[1].get(M.head[1],0)==positive[L-j-1] in (0,1)
                    M.step()
                    reverse_cells+=1
                assert M.s==27 and M.head[1]==left and M.tapes[1][left]==2
                assert payload()==positive and tuple(M.out)==prefix
                M.step()
                assert M.s==13 and M.head[1]==left and tuple(M.out)==prefix+(1,)
                assert M.t==t0+L+2 and payload()==positive
                returned=payload();payload_checks+=len(returned)
                for a in product((0,1),repeat=mx):
                    assert N.raw_verify(returned,a)==(N.raw_verify(F,a) and all(a[j]==x for j,x in enumerate(M.out)))
                    prefix_checks+=1
                returns+=1;emitted1+=1;elapsed+=M.t-t0
            else:
                prefix=tuple(M.out);M.step()
                assert tuple(M.out[:len(prefix)])==prefix
                if len(M.out)>len(prefix):
                    assert ans and M.out[-1]==0 and M.s==13
                    emitted0+=1
            assert M.t<1000000
        assert M.s==T.q and tuple(M.out)==(desired,)*mx and N.raw_verify(F,tuple(M.out))
        runs+=1;steps+=M.t
print("actual correct-source full runs",runs,"positive returns",returns,"reverse data cells",reverse_cells,
      "single sign writes",sign_writes,"ones emitted",emitted1,"zeros emitted",emitted0,
      "retained query bits",payload_checks,"valuation prefix checks",prefix_checks,
      "exact positive-return elapsed",elapsed,"total steps",steps)
