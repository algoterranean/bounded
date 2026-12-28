"""Actual native five-work-tape finite fixture for oblivious neighbor sweep.
Fixed B,H unrolled in finite control; not the general variable-H compiler.
Outputs a terminal bit, not a SAT solver. Genuine head positions checked."""
from pathlib import Path
from itertools import product
import random,sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
from native_wrapper1130 import Row, Machine, serialize, parse, scan_index

def compile_fixture(B,H):
    # A local update: new[j]=old[j] XOR old[j+1], blank sentinel interpreted 0.
    states=[('start',)]+[('load',j) for j in range(B)]+[('rewload',j) for j in range(B)]
    for h in range(H):
        states += [('read',h,j) for j in range(B)]
        states += [('write',h,j,b) for j in range(B) for b in (0,1)]
        states += [('rew',h,j) for j in range(B)]
    states += [('end',)]
    ids={s:i for i,s in enumerate(states)};q=len(states)
    def rule(i,a,w):
        s=states[i];tag=s[0];writes=list(w);moves=[1]*5;im=1
        if tag=='start':
            im=2;dest=('load',0)
        elif tag=='load':
            j=s[1];writes[0]=a if a in (1,2) else 1;moves[0]=2;im=2
            dest=('load',j+1) if j+1<B else ('rewload',0)
        elif tag=='rewload':
            j=s[1];moves[0]=0
            dest=('rewload',j+1) if j+1<B else (('read',0,0) if H else ('end',))
        elif tag=='read':
            h,j=s[1:];src=h%2
            moves[src]=2;dest=('write',h,j,int(w[src]==2))
        elif tag=='write':
            h,j,b=s[1:];src=h%2;dst=1-src
            writes[dst]=1+(b^int(w[src]==2));moves[dst]=2
            dest=('read',h,j+1) if j+1<B else ('rew',h,0)
        elif tag=='rew':
            h,j=s[1:];moves[0]=moves[1]=0
            dest=('rew',h,j+1) if j+1<B else (('read',h+1,0) if h+1<H else ('end',))
        elif tag=='end':
            dest=q if w[H%2]==2 else q+1
        else: raise AssertionError
        return Row(dest if isinstance(dest,int) else ids[dest],tuple(writes+[im]+moves))
    return q,rule

def predict(B,H,t):
    S=2*B+1
    if t<=B+1:
        return (t, [max(0,t-1),0,0,0,0])
    elif t<=S:
        return (B+1,[S-t,0,0,0,0])
    h,u=divmod(t-S,3*B)
    if h>=H:return (B+1,[0]*5)
    if u<=2*B:
        a,b=(u+1)//2,u//2
        hs=[a,b] if h%2==0 else [b,a]
    else: hs=[3*B-u]*2
    return (B+1,hs+[0]*3)

rng=random.Random(1310); controls=runs=0
for B in range(1,9):
    for H in range(5):
        q,rule=compile_fixture(B,H)
        for _ in range(6):
            F=tuple(rng.randrange(2) for _ in range(B)); M=Machine(F,5,q,rule)
            tau=2*B+1+3*B*H+1
            for t in range(tau+1):
                ph,heads=predict(B,H,t)
                assert (M.h,M.head)==(ph,heads), (B,H,t,M.h,M.head,ph,heads)
                controls+=1
                if t<tau:
                    assert M.s<q
                    M.step()
            v=list(F)
            for _ in range(H):v=[v[j]^(v[j+1] if j+1<B else 0) for j in range(B)]
            assert M.t==tau and M.s==(q if v[0] else q+1)
            assert [M.tapes[H%2].get(i,0)-1 for i in range(B)]==v
            runs+=1
q,rule=compile_fixture(2,1)
rows=[rule(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5)]
code=serialize(rows,q,5); parsed=parse(code,5)
assert parsed and parsed==(q,tuple(rows))
M=Machine((1,0),5,q,lambda s,a,w: parsed[1][scan_index(s,a,w)])
assert M.run(100)==q
print(runs,"actual native fixture runs;",controls,"head schedule row controls;",len(rows),"serialized rows replayed")
