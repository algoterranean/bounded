"""Actual original wrapper state26 sign clear and state27 output prefix."""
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
def residue():
    return N.serialize([
       N.Row(2 if s==0 else 3,tuple(w)+(1,)*6) if a==3 else
       N.Row((s+int(a in(1,2)))%2,tuple(w)+(2,)+(1,)*5)
       for s,a,w in product(range(2),range(4),product(range(3),repeat=5))],2,5)
runs=prefixes=checks=flips=changed=retained=emits=verified=steps=0
for mode,E in enumerate((constant(True),constant(False),residue())):
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    row=lru_cache(None)(T.decode_literal)
    for cap in range(4 if mode<2 else 2):
        C=[[(j,bool(mode))] for j in range(cap+1)]
        F=N.encode_formula(C);mx=cap+1;base=mx+2
        M=N.Machine(F,2,T.q,row)
        def payload():
            p=base;bits=[]
            while M.tapes[1].get(p,0)!=2:
                bits.append(M.tapes[1].get(p,0));p+=1
            return tuple(bits)
        while M.s<T.q:
            if M.s==13:
                v=len(M.out)
                Q=payload()
                assert Q==F+tuple(b for j,a in enumerate(M.out)for b in N.encode_formula([[(j,bool(a))]]))
                for a in product((0,1),repeat=mx):
                    assert N.raw_verify(Q,a)==(N.raw_verify(F,a) and all(a[j]==x for j,x in enumerate(M.out)))
                    checks+=1
                prefixes+=1
            if M.s==26:
                v=len(M.out);old=payload();pre=tuple(M.out);p=M.head[1]
                before=len(old)-len(N.encode_formula([[(v,False)]]))
                assert p==base+before+5 and M.tapes[1][p]==1
                M.step()
                assert M.s==27 and M.head[1]==p-1 and tuple(M.out)==pre
                new=payload()
                assert new==old[:before]+N.encode_formula([[(v,True)]])
                assert sum(a!=b for a,b in zip(old,new))==1
                flips+=1;changed+=1;retained+=len(old)-1
            elif M.s==27 and M.tapes[1].get(M.head[1],0)==2:
                pre=tuple(M.out);Q=payload();M.step()
                assert M.s==13 and tuple(M.out)==pre+(1,) and payload()==Q
                emits+=1
            else:
                pre=tuple(M.out);M.step();assert tuple(M.out[:len(pre)])==pre
            assert M.t<2000000
        assert M.s==T.q and len(M.out)==mx
        if mode<2:
            assert N.raw_verify(F,tuple(M.out))
            verified+=1
        runs+=1;steps+=M.t
print("actual physical prefix runs",runs,"state13 prefixes",prefixes,"valuation checks",checks,
      "sign clears",flips,"changed bits",changed,"retained query bits",retained,
      "positive emits",emits,"actual correct-source final Val",verified,"steps",steps)
