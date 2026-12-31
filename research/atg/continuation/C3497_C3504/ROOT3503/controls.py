"""Actual left/direct and moving/rewind source-terminal return regression.
The constant finite source is correct only on these chosen query families.
The prior pre-return YES contract would miss the genuine left branch.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
runs=rounds=direct_yes=rew_yes=direct_no=rew_no=valuations=steps=0
for sign in (True,False):
 for im in (1,2):
    E=N.serialize([N.Row(1 if sign else 2,tuple(w)+(im,)+(1,)*5)
                   for a,w in product(range(4),product(range(3),repeat=5))],1,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I);row=lru_cache(None)(T.decode_literal)
    for m in range(1,5):
        desired=int(not sign)
        F=N.encode_formula([[(j,bool(desired))] for j in range(m)])
        M=N.Machine(F,2,T.q,row);left=m+1;base=m+2
        qrew=False;direct=0
        while M.s<T.q:
            if M.s==13:
                p=base;U=[]
                while M.tapes[1].get(p,0)!=2:
                    U.append(M.tapes[1].get(p,0));p+=1
                U=tuple(U)
                expected=F+tuple(b for j,x in enumerate(M.out)for b in N.encode_formula([[(j,bool(x))]]))
                assert U==expected and tuple(M.out)==(desired,)*len(M.out)
                for w in product((0,1),repeat=m):
                    assert N.raw_verify(U,w)==(N.raw_verify(F,w) and tuple(w[:len(M.out)])==tuple(M.out))
                    valuations+=1
                qrew=False
            if M.s==67:rounds+=1
            z=T.decode(M.s)
            if z is not None and z[0]=='call' and z[1][0]=='qrew':
                qrew=True
            # Returned source branch may go directly from clear_left to
            # state13 or 24; qrew is not necessary for the left source.
            before=M.s
            z0=z
            M.step()
            if M.s in (13,24) and z0 is not None and z0[0]=='call':
                if sign:
                    assert M.s==13 and M.out[-1]==0
                    if qrew:rew_yes+=1
                    else:direct_yes+=1
                else:
                    assert M.s==24
                    if qrew:rew_no+=1
                    else:direct_no+=1
            assert M.t<1000000
        assert M.s==T.q and tuple(M.out)==(desired,)*m and N.raw_verify(F,tuple(M.out))
        runs+=1;steps+=M.t
assert direct_yes and rew_yes and direct_no and rew_no
print('actual full source-return runs',runs,'query rounds',rounds,'direct YES',direct_yes,'rewind YES',rew_yes,'direct NO',direct_no,'rewind NO',rew_no,'prefix Val checks',valuations,'physical steps',steps)
