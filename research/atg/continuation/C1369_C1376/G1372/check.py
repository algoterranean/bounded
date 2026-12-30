"""Exact pinned native physical timer controls and synthetic fuel-only enumeration.
The crypto argument is symbolic, not tested security. Never materialize large histories.
"""
from pathlib import Path
from itertools import product
import sys
sys.dont_write_bytecode=True
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C1201'),str(base/'C1241_C1248'/'A1242')]
from native_wrapper1130 import Machine,serialize,parse,scan_index,Row
from clock_native import compiler,counter_pred
# Fixed old marked raw [empty clause], UNSAT for every assignment.
F0=(0,0,0,0,0,1,1)
controls=0; row_controls=0
for n in range(1,7):
    H=2**n
    q,rule,L=compiler(H,0)
    rows=[rule(i,a,w) for i in range(q) for a in range(4) for w in product(range(3),repeat=5)]
    e=serialize(rows,q,5); decoded=parse(e,5)
    assert decoded==(q,tuple(rows))
    row_controls+=len(rows)
    tau=(H+1)*(2*L+3)
    d=n+2*L+3
    for F in ((),F0,(1,)):
        m=Machine(F,5,q,lambda s,a,w:decoded[1][scan_index(s,a,w)])
        for _ in range(2*L+3):m.step()
        for t in range(H*(2*L+3)+1):
            h,b=counter_pred(H,L,t)
            assert m.head[4]==h and [m.tapes[4].get(i,0) for i in range(1,L+1)]==b
            assert m.h==0 and m.head[:4]==[0]*4 and all(not any(tape.values()) for tape in m.tapes[:4])
            controls+=1
            if t<H*(2*L+3):assert m.s<q; m.step()
        assert m.s==q+1 and m.t==tau<=(len(F)+2)**d
    # Synthetic test of resource-only recovery (f here is NOT assumed one-way).
    f=lambda x: (3*x+1)%(2**n)
    for ys in product(range(2**n),repeat=2) if n<=4 else [tuple((f(x) for x in (n,n+1)))]:
        recovered=[next(x for x in range(min(2**n,tau)) if f(x)==y) for y in ys]
        assert [f(x) for x in recovered]==list(ys)
print(f'actual physical timer/state controls={controls}; serialized/parsed native transition rows={row_controls}; complete')

# Add unreachable payload states: terminal indexes move, reachable transitions
# and actual history are identical for all same-length payloads.
code_payload_controls=0
for n in range(1,5):
    H=2**n;q,rule,L=compiler(H,0);p=2*n;Q=q+p
    snapshots=[]
    for payload in ((0,)*p,(1,)*p,tuple(i%2 for i in range(p))):
        def full(i,a,w):
            if i<q:
                r=rule(i,a,w)
                return Row(r.dest if r.dest<q else Q+(r.dest-q),r.actions)
            return Row(i,(payload[i-q],0,0,0,0,1,1,1,1,1,1))
        rows=tuple(full(i,a,w) for i in range(Q) for a in range(4) for w in product(range(3),repeat=5))
        code=serialize(rows,Q,5);pp=parse(code,5);assert pp==(Q,rows)
        assert tuple(pp[1][scan_index(i,0,(0,)*5)].actions[0] for i in range(q,Q))==payload
        m=Machine(F0,5,Q,lambda i,a,w:pp[1][scan_index(i,a,w)])
        history=[]
        while True:
            history.append((m.s,m.h,tuple(m.head),tuple(tuple(sorted(tape.items())) for tape in m.tapes)))
            if m.s>=Q:break
            m.step()
        assert m.s==Q+1 and m.t==(H+1)*(2*L+3)
        snapshots.append(history)
    assert snapshots[0]==snapshots[1]==snapshots[2]
    code_payload_controls+=len(snapshots[0])*2
print(f'unreachable payload history equality controls={code_payload_controls}')
