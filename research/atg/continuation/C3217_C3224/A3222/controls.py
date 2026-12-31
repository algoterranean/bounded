"""Actual fixed exhaustive native solver from R3161 parser with YES restored.
Counts physical elapsed on the literal always-UNSAT repeated-empty-clause family.
No allocation of huge complete histories."""
from pathlib import Path
from itertools import product
from collections import deque
import sys
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C2009_C2016/G2012'))
sys.path.insert(0,str(D/'C3161_C3168/R3161'))
import outer as O
import hidden_witness as B
N=O.N;P=B.P;YES=P.YES;NO=P.NO
def step(s,a,w):
    if s[0] in ('start3161','scan3161','work3161','raw3161'):
        return B.step(s,a,w)
    return P.step(s,a,w,0)
ss=[B.START];ix={B.START:0};todo=deque(ss)
while todo:
    s=todo.popleft()
    for a,w in product(range(4),range(3)):
        t,_=step(s,a,w)
        if t not in (YES,NO) and t not in ix:ix[t]=len(ss);ss.append(t);todo.append(t)
q=len(ss);default=N.Row(q+1,(0,)*5+(1,)*6);rows=[default]*(q*N.SCAN_D)
for s in ss:
    for a,w in product(range(4),range(3)):
        t,(rm,wr,wm)=step(s,a,w)
        dest=q if t==YES else q+1 if t==NO else ix[t]
        rows[N.scan_index(ix[s],a,(w,0,0,0,0))]=N.Row(dest,(w if wr is None else wr,0,0,0,0,rm,wm,1,1,1,1))
def bits(r):return bytes(N.bits(r.dest,N.width(q)))+bytes(z for a in r.actions for z in N.bits(a,2))
rl=N.width(q)+22;E=bytearray(b'\x01'*q+b'\x00'+bits(default)*len(rows)+b'\x01')
for i,r in enumerate(rows):
    if r!=default:E[q+1+i*rl:q+1+(i+1)*rl]=bits(r)
assert N.parse(E,5)==(q,tuple(rows))
def run(F,trace=False):
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[O.P.snap(M)]if trace else [];trials=0
    while M.s<q:
        if M.s==ix[('trial',)]:trials+=1
        M.step()
        if trace:H.append(O.P.snap(M))
    return M,trials,H
for j in (1,2):
    F=tuple(N.encode_formula([[]]*j)); M,trials,_=run(F)
    assert M.s==q+1 and trials==2**len(F) and M.t>=2**len(F)
    d=12
    assert M.t<(len(F)+2)**d
    print('actual legal UNSAT raw bits',len(F),'trials',trials,'real elapsed',M.t,'timely degree',d)
# Small actual genuine passing Q checks on the corrected machine.
Qchecks=0
for C,w in [([],()),([[(0,0)]],(0,))]:
    F=tuple(N.encode_formula(C));M,trials,H=run(F,True);assert M.s==q and N.raw_verify(F,w)
    d=4;z=O.packet(O.P.build(E,F,H,d,w))
    assert O.qcheck(E,O.mark((1,)*d),O.mark(F),O.mark(w),z,(q,rows));Qchecks+=1
print('actual native states',q,'raw code bits',len(E),'genuine positive Q controls',Qchecks)
