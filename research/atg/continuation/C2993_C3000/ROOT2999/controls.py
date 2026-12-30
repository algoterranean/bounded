"""Actual fixed native binary counter, counts literal open clauses and enumerates 2^m values."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
q=9

def transition(s,a,w):
    write=list(w); im=1; move=[1]*5; dest=q+1
    if s==0: # left input wall; cell0 tape sentinel
        dest=1;im=2;move[0]=2
    elif s==1: # token first bit or raw right-end
        if a==3:
            dest=6;move[0]=0
        elif a in (1,2):
            dest=2 if a==1 else 3;im=2
    elif s==2: # first bit zero
        if a in (1,2):dest=4 if a==1 else 5;im=2
    elif s==3: # first bit nonzero
        if a in (1,2):dest=5;im=2
    elif s==4: # first two bits zero
        if a in (1,2):
            dest=1;im=2
            if a==1: # token 000 = open; append a zero counter digit
                write[0]=1;move[0]=2
    elif s==5:
        if a in (1,2):dest=1;im=2
    elif s in (6,8): # rewind left until sentinel
        if w[0]==0:dest=7;move[0]=2
        else:dest=s;move[0]=0
    elif s==7: # little-endian binary carry
        if w[0]==0:dest=q
        elif w[0]==1:write[0]=2;move[0]=0;dest=8
        else:write[0]=1;move[0]=2;dest=7
    return N.Row(dest,tuple(write)+(im,)+tuple(move))
rows=[transition(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5)]
E=N.serialize(rows,q,5)
parsed=N.parse(E,5);assert parsed==(q,tuple(rows))
for m in range(5):
    F=N.encode_formula([[(0,True),(0,False)]]*m)
    witness=() if m==0 else (True,)
    assert N.raw_verify(F,witness)
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    starts=0
    while M.s<q:
        if M.s==7 and M.head[0]==1:starts+=1
        M.step();H.append(Q.snap(M))
    t=M.t
    assert M.s==q and starts==2**m and t>=2**m
    d=m+5
    assert t<=(len(F)+2)**d
    K=Q.build(E,F,H,d,witness)
    assert Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(witness),K,parsed)
    assert len(K.trace)>=t+1
    print(f'clauses={m} raw_bits={len(F)} counter_values={starts} time={t} trace_bits={len(K.trace)} actual_Q=pass')
print('fixed physical native states',q,'literal code bits',len(E))
