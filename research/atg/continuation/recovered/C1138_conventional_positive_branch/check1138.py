from random import Random
from itertools import product
from native_wrapper1130 import Row, Machine,scan_index,SCAN_D
from NativeCircuit1138 import compile_decision
r=Random(1138);counts={}
def add(k,n=1):counts[k]=counts.get(k,0)+n
# Exact finite nested bounded-witness controls. Finite models saturate
# descending families of nested finite sets, illustrating the proof.
for _ in range(30000):
    Y,F,W=[r.randrange(1,8) for _ in range(3)]
    ylev=[r.randrange(0,6) for _ in range(Y)]
    wlev=[r.randrange(0,6) for _ in range(W)]
    R=[[[r.randrange(2) for _ in range(W)] for _ in range(F)] for _ in range(Y)]
    good=[y for y in range(Y) if all(any(R[y][f]) for f in range(F))]
    if good:
        k=min(max(ylev[y],*(min(wlev[w] for w in range(W) if R[y][f][w]) for f in range(F))) for y in good)
        assert any(ylev[y]<=k and all(any(wlev[w]<=k and R[y][f][w] for w in range(W)) for f in range(F)) for y in range(Y))
        add('finite common bound when total')
    for y in range(Y):
        surviving=[set(f for f in range(F) if not any(wlev[w]<=k and R[y][f][w] for w in range(W))) for k in range(6)]
        assert all(surviving[k+1]<=surviving[k] for k in range(5))
        if all(surviving):assert set.intersection(*surviving)
        add('nested witness saturation profile')
# Exact native circuit replay.
for _ in range(12):
    q=r.randrange(1,4);n=r.randrange(0,5);H=r.randrange(1,5)
    rows=tuple(Row(r.randrange(q+2),tuple(r.randrange(3) for _ in range(11))) for j in range(q*SCAN_D))
    C,S,I,Hs,T=compile_decision(rows,q,n,H)
    for F in product((0,1),repeat=n):
        M=Machine(F,5,q,lambda z,a,w:rows[scan_index(z,a,w)])
        M.run(H)
        assert C.eval(F,S)==tuple(int(i==M.s) for i in range(q+2))
        assert C.eval(F,I)==tuple(int(i==M.h) for i in range(n+2))
        for k in range(5):
            assert C.eval(F,Hs[k])==tuple(int(i==M.head[k]) for i in range(H+1))
            for j in range(H+1):
                assert C.eval(F,T[k][j])==tuple(int(v==M.tapes[k].get(j,0)) for v in range(3))
                add('native circuit tape-cell comparison',3)
        add('native circuit state and head checks',q+2+n+2+5*(H+1))
    add('actual Boolean gates compiled',len(C.g))
# Deliberate input-dependent parity machines (direct and via work tape)
# exercise nonconstant Boolean circuitry, not only random easy halts.
def parity_rows(use_tape):
    q=4 if use_tape else 2
    rows=[]
    for z in range(q):
        for a in range(4):
            for w in product(range(3),repeat=5):
                if not use_tape:
                    dest=(q if z else q+1) if a==3 else (z^(a==2))
                    actions=(0,0,0,0,0,2,1,1,1,1,1)
                elif z==0:
                    dest=1;actions=(0,0,0,0,0,2,2,1,1,1,1)
                elif z==1:
                    if a==3:dest=2;actions=(0,0,0,0,0,1,0,1,1,1,1)
                    else:dest=1;actions=(a if a<3 else 0,0,0,0,0,2,2,1,1,1,1)
                else:
                    if w[0]==0:dest=q if z==3 else q+1
                    else:dest=2+((z-2)^(w[0]==2))
                    actions=(w[0],0,0,0,0,1,0,1,1,1,1)
                rows.append(Row(dest,actions))
    return q,tuple(rows)
for use_tape in (False,True):
    q,rows=parity_rows(use_tape)
    for n in range(1,5):
        H=2*n+4 if use_tape else n+2
        C,S,I,Hs,T=compile_decision(rows,q,n,H)
        for F in product((0,1),repeat=n):
            M=Machine(F,5,q,lambda z,a,w:rows[scan_index(z,a,w)])
            M.run(H)
            assert M.s==(q if sum(F)%2 else q+1)
            assert C.eval(F,S)==tuple(int(i==M.s) for i in range(q+2))
            for k in range(5):
                for j in range(H+1):
                    assert C.eval(F,T[k][j])==tuple(int(v==M.tapes[k].get(j,0)) for v in range(3))
                    add('input-dependent tape-cell comparisons',3)
            add('parity native circuits and terminal verdict',q+2)
        add('actual Boolean gates compiled',len(C.g))
for _ in range(20000):
    t,d,b,width=[r.randrange(1,300) for _ in range(4)]
    assert t<=b+(t+1)*width+1
    assert d<=(d+1)*(t+1)+1 and t<=(d+1)*(t+1)+1
    n=r.randrange(1,300);B=r.randrange(n,n+300);m=r.randrange(0,B+1);tt=r.randrange(0,B+1);c=r.randrange(1,6)
    assert (m+tt+n+2)**c<=(B+2)**(3*c)
    add('literal record and circuit scale checks',4)
for k,v in counts.items():print(k,v)
print('TOTAL',sum(counts.values()))
