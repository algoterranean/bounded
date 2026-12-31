"""Actual cross-round repeated-key conflict caused solely by CP order."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3217_C3224/D3218'))
sys.path.insert(0,str(D/'C3241_C3248/G3244'))
from rank_sat import Reduction
from source3244 import *
# Physical scanner accepts raw iff sixth bit 1 (negative first literal).
# State0 at left marker, states1..6 read raw; no other semantic oracle.
q=7;rows=[]
for state in range(q):
 for a in range(4):
    if state<6:d=state+1;mv=2
    else:d=q if a==2 else q+1;mv=1
    rows.extend([N.Row(d,(0,)*5+(mv,)+(1,)*5)]*243)
E=N.serialize(rows,q,5);ep=N.parse(E,5);u=O.mark((1,))
assert ep==(q,tuple(rows))
def response(F,a):
 M=N.Machine(F,5,q,lambda s,b,w:rows[N.scan_index(s,b,w)])
 H=[P.snap(M)]
 while M.s<q:M.step();H.append(P.snap(M))
 assert M.t==7 and M.t<=len(F)+2
 return O.packet(P.build(E,F,H,1,a))
A=raw([[(0,1)]])
B=raw([[(1,1)]])
R=Reduction((1,0,0,0,0,0,0,1),(2,2,2),2,0b11)
assert A[5]==B[5]==0 and R.raw[5]==1
z1=response(A,None);assert O.qcheck(E,u,O.mark(A),O.mark((0,)),z1,ep)
terms=((1,0)*3,(0,1)*3)
res=[];prefix=None
for w in (terms[0]+terms[1],terms[1]+terms[0]):
 assert R.cp(w)
 a=R.up(w);assert R.down(a)==w
 z2=response(tuple(R.raw),a);assert O.qcheck(E,u,O.mark(R.raw),O.mark(()),z2,ep)
 f=O.fields(z2)
 if prefix is None:prefix=f[:4]
 assert f[:4]==prefix
 b=O.unmark(f[4])[0]
 # same prior literal NO record A. One CP ordering reveals a valid challenge
 # on that repeated raw; the other instead emits fresh B with invalid challenge.
 F,wc=(A,(1,))if b else (B,(0,0))
 z3=response(F,None)
 ok=O.qcheck(E,u,O.mark(F),O.mark(wc),z3,ep)
 assert ok==(not bool(b))
 res.append((b,F==A,ok))
assert res==[(1,True,False),(0,False,True)]
print('actual repeated-key reversal vs passing fresh key, same code and first NO, same second YES full trace/clock',res,'q',q,'elapsed',7,'rank raw bits',len(R.raw),flush=True)
