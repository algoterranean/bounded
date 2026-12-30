"""Real historical five-tape wrapper, stage-dependent exact durations.
Two-tape source has designated live barrier state per unfinished phase."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import Row,Machine,parse,serialize,scan_index

def compile_stage(E,Ls,Bs):
    q,rs=parse(E,2);r=len(Ls)
    assert r==len(Bs)+1 and len(set(Bs))==len(Bs) and all(L>=1 for L in Ls)
    labels=[]
    # Put actual initial state first.
    for j,L in enumerate(Ls):
        for s in range(q+2):
            labels.extend(('init',j,s,i) for i in range(L))
            labels.extend(('return',j,s,i) for i in range(L))
            labels.append(('tick',j,s))
            for c in range(2):
                labels.extend(('inc',j,s,c,i) for i in range(L))
                labels.extend(('rew',j,s,c,i) for i in range(L))
    idx={z:i for i,z in enumerate(labels)};Q=len(labels)
    rows=[]
    for z,a,w in product(labels,range(4),product(range(3),repeat=5)):
        out=list(w);move=[1]*5;im=1
        k,j,s,*rest=z;L=Ls[j]
        if k=='init':
            i=rest[0];out[2]=1;move[2]=2
            t=('init',j,s,i+1) if i+1<L else ('return',j,s,0)
        elif k=='return':
            i=rest[0];move[2]=0
            t=('return',j,s,i+1) if i+1<L else ('tick',j,s)
        elif k=='tick':
            if s<q and not (j<len(Bs) and s==Bs[j]):
                rr=rs[scan_index(s,a,w[:2])]
                out[0],out[1],im,move[0],move[1],_=rr.actions
                s=rr.dest
            t=('inc',j,s,1,0)
        elif k=='inc':
            c,i=rest;v=int(w[2]==2)+c
            out[2]=1+v%2;move[2]=2
            t=('inc',j,s,v//2,i+1) if i+1<L else ('rew',j,s,v//2,0)
        else:
            c,i=rest;move[2]=0
            if i+1<L:t=('rew',j,s,c,i+1)
            elif not c:t=('tick',j,s)
            elif s>=q:t=Q if s==q else Q+1
            elif j<len(Bs) and s==Bs[j]:t=('init',j+1,s,0)
            else:t=Q+1
        rows.append(Row(t if isinstance(t,int) else idx[t],
                        tuple(out)+(im,)+tuple(move)))
    return serialize(rows,Q,5)

def sample():
    q=6; rows=[]
    for s,a,w in product(range(q),range(4),product(range(3),repeat=2)):
        im=1
        if s==0:dest,im=1,2
        elif s==2:dest=3 # resume first barrier
        elif s==4:dest=5 # resume second barrier
        elif s in (1,3):
            if a==1:dest=q
            elif a==2:dest,im=s+1,2
            else:dest=q+1
        else:dest=q if a==1 else q+1
        rows.append(Row(dest,tuple(w)+(im,1,1,0)))
    return serialize(rows,q,2)
def duration(L):return 2*L+(2*L+1)*2**L

E=sample();Ls=[1,1,2];Bs=[2,4];V=compile_stage(E,Ls,Bs)
q,rows=parse(V,5);eq,ers=parse(E,2)
clock=[sum(duration(L) for L in Ls[:i+1]) for i in range(len(Ls))]
count=0
for n in range(5):
    for F in product((0,1),repeat=n):
        base=Machine(F,2,eq,lambda s,a,w:ers[scan_index(s,a,w)])
        base.run(100)
        assert base.s>=eq
        # source phase count follows number of consecutive initial 1 bits, capped at two
        j=0
        while j<2 and j<n and F[j]==1:j+=1
        M=Machine(F,5,q,lambda s,a,w:rows[scan_index(s,a,w)])
        M.run(clock[-1]+1)
        assert M.t==clock[j] and M.s==(q if base.s==eq else q+1)
        assert M.head[:2]==base.head and M.tapes[:2]==base.tapes and M.h==base.h
        assert M.head[2]==0 and all(M.tapes[2][k]==1 for k in range(Ls[j]))
        count+=1
# Explicit budget failure on first phase: no barrier and not terminal after 2 ticks.
Vbad=compile_stage(E,[1],[]);qb,rbs=parse(Vbad,5)
M=Machine((1,1,0),5,qb,lambda s,a,w:rbs[scan_index(s,a,w)])
M.run(duration(1)+1)
assert M.t==duration(1) and M.s==qb+1
print('actual native stage clocks',clock,'controls',count,'plus one budget failure')
