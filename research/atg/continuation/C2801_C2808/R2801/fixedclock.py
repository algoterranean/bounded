"""Actual historical native 5-tape fixed-duration wrapper of a 2-tape
source. The unread append port is ignored; the source terminal sign is retained."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import Row,Machine,parse,serialize,scan_index,constant_output

def compile_clock(E,L):
    assert L>=1
    q,rs=parse(E,2)
    # Setup: L writes zero bits (= ternary 1), L fixed rewinds.
    labels=[('init',i) for i in range(L)]+[('return',i) for i in range(L)]
    for s in range(q+2):
        labels.append(('tick',s))
        for c in range(2):
            labels.extend(('inc',s,c,i) for i in range(L))
            labels.extend(('rew',s,c,i) for i in range(L))
    idx={z:i for i,z in enumerate(labels)};Q=len(labels)
    rows=[]
    for z,a,w in product(labels,range(4),product(range(3),repeat=5)):
        out=list(w);move=[1]*5;im=1
        k=z[0]
        if k=='init':
            i=z[1];out[2]=1;move[2]=2
            t=('init',i+1) if i+1<L else ('return',0)
        elif k=='return':
            i=z[1];move[2]=0
            t=('return',i+1) if i+1<L else ('tick',0)
        elif k=='tick':
            s=z[1]
            if s<q:
                r=rs[scan_index(s,a,w[:2])]
                out[0],out[1],im,move[0],move[1],_=r.actions
                s=r.dest
            t=('inc',s,1,0)
        elif k=='inc':
            _,s,c,i=z
            bit=int(w[2]==2);v=bit+c
            out[2]=1+v%2;move[2]=2
            t=('inc',s,v//2,i+1) if i+1<L else ('rew',s,v//2,0)
        else:
            _,s,c,i=z;move[2]=0
            if i+1<L:t=('rew',s,c,i+1)
            elif c:t=Q if s==q else Q+1
            else:t=('tick',s)
        rows.append(Row(t if isinstance(t,int) else idx[t],
                        tuple(out)+(im,)+tuple(move)))
    return serialize(rows,Q,5)

def run(E,k,F,bound):
    q,rs=parse(E,k); M=Machine(F,k,q,lambda s,a,w:rs[scan_index(s,a,w)])
    M.run(bound);return M

def data_dependent():
    # 0: advance from sentinel. 1: zero input halts YES immediately;
    # one input goes to state 2, then NO; empty rejects immediately.
    q=3;rows=[]
    for s,a,w in product(range(q),range(4),product(range(3),repeat=2)):
        dest,im=(1,2) if s==0 else ((q,1) if a==1 else ((2,2) if a==2 and s==1 else (q+1,1)))
        if s==2:dest,im=q+1,1
        rows.append(Row(dest,tuple(w)+(im,1,1,0)))
    return serialize(rows,q,2)

count=0
for E in [constant_output((),True),constant_output((),False),data_dependent()]:
    for L in (1,2,3):
        V=compile_clock(E,L);T=2*L+(2*L+1)*2**L
        q,rs=parse(V,5)
        # Parse once; run original and wrapper on actual inputs.
        for F in [(),(0,),(1,),(1,0),(0,1,1)]:
            old=run(E,2,F,2**L)
            M=Machine(F,5,q,lambda s,a,w:rs[scan_index(s,a,w)])
            M.run(T+1)
            assert M.t==T and M.s==(q if old.s==old.q else q+1)
            assert M.head[:2]==old.head and M.tapes[:2]==old.tapes and M.h==old.h
            assert M.head[2]==0 and all(M.tapes[2].get(i)==1 for i in range(L))
            count+=1
print("actual fixed-duration five-tape controls",count)
