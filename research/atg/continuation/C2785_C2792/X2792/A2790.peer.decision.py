"""Independent five-tape counterpart of A2790's tested two-tape guard.
Only exercises a toy underlying source, not a complete Levin solver."""
import sys
from itertools import product
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import Row,Machine,parse,serialize,scan_index

def guarded(e,target):
    old,rows=parse(e,5)
    rewind=len(target)+2;offset=rewind+1;q=offset+old
    rr=[]
    for z,a,w in product(range(q),range(4),product(range(3),repeat=5)):
        if z>=offset:
            r=rows[scan_index(z-offset,a,w)]
            rr.append(Row(offset+r.dest,r.actions));continue
        dest=rewind;im=1
        if z==0:dest,im=(1,2) if a==0 else (rewind,1)
        elif z==rewind:dest,im=(offset,1) if a==0 else (rewind,0)
        else:
            i=z-1
            if i==len(target):dest=q+1 if a==3 else rewind
            elif a==target[i]+1:dest,im=z+1,2
        rr.append(Row(dest,tuple(w)+(im,)+(1,)*5))
    return serialize(rr,q,5)

def run(e,F):
    q,rs=parse(e,5);M=Machine(F,5,q,lambda z,a,w:rs[scan_index(z,a,w)])
    while M.s<q:
        assert M.t<1000;M.step()
    return M

# Base requires exact original start sentinel, initial blank cells and
# heads; writes distinct values at one step. Any incorrect origin/state
# can change its sign or final physical tapes.
def old():
    rows=[]
    for z,a,w in product(range(1),range(4),product(range(3),repeat=5)):
        yes=(a==0 and not any(w))
        rows.append(Row(1 if yes else 2,(1,2,1,2,1,2,2,1,1,1,1)))
    return serialize(rows,1,5)

count=0
words=[z for n in range(4) for z in product((0,1),repeat=n)]
base=old()
for target in words:
    E=guarded(base,target)
    for F in words:
        M=run(E,F);q=M.q
        if F==target:
            assert M.s==q+1 and all(not any(tape.values()) for tape in M.tapes)
            assert M.head==[0]*5 and M.t==len(F)+2
        else:
            B=run(base,F)
            assert M.s==q and B.s==B.q
            assert M.tapes==B.tapes and M.head==B.head and M.h==B.h
        count+=1
print("independent five-tape decision exact match/full restart physical checks",count)
