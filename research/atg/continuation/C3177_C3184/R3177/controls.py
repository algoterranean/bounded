"""Native actual halting activation and full outer Q latch controls."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as O
N=O.N;P=O.P

# Real historical dense decision machine. Rows from state i to i+1,
# or fixed self-loop. Candidate E is the one-step native NO.
def chain(q,lo=False):
    rows=[N.Row(s if lo else s+1 if s+1<q else q+1,
                (1,0,2,0,1,2,2,0,1,2,1))
          for s in range(q) for a in range(4) for W in product(range(3),repeat=5)]
    return N.serialize(rows,q,5),(q,rows)

def machine(F,ep):
    q,rows=ep
    return N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])

# Activation evaluates actual native machine M on empty fixed raw.
# Bounded by explicit unary d and stops at a genuine first terminal.
def boundedHalt(ep,d):
    m=machine((),ep);q,_=ep
    for _ in range(d):
        if m.s>=q:return True
        m.step()
    return m.s>=q

D=3;E,ep=chain(1)
F=tuple(N.encode_formula([[(0,1)]]));Fm=O.mark(F);w=O.mark((1,))
assert O.val(Fm,w)
m=machine(F,ep);history=[P.snap(m)]
while m.s<ep[0]:m.step();history.append(P.snap(m))
assert m.s==ep[0]+1 and m.t==1
prefix=(Fm,w);dummy=(bytearray(),bytearray());nil=bytearray()
ct=0;simct=0;semantic=0
ds=range(1,13)
ps={d:O.packet(P.build(E,F,history,d,None)) for d in ds}
for steps in list(range(1,9))+[None]:
    M,mp=chain(steps if steps is not None else 1,steps is None)
    for d in ds:
        halt=boundedHalt(mp,d);simct+=1
        assert halt==(steps is not None and steps<=d)
        enabled=d>=D and halt
        u=O.mark([1]*d);z=ps[d]
        # Finite fixture suffix has two possible critical positions, selected by
        # branch. Not a purported global extracted winning source.
        for branch in (1,2):
            nominal=[prefix if enabled else dummy,
                     prefix if branch==1 else dummy,
                     prefix if branch==2 else dummy]
            passed=[]
            for a in nominal:
                a=a if all(passed) else dummy
                reply=z if a==prefix else nil
                passed.append(O.qcheck(E,u,*a,reply,ep));ct+=1
            expected=0 if enabled else branch
            assert passed==[i!=expected for i in range(3)]
            for keep in product((False,True),repeat=3):
                assert any(keep[i] and not b for i,b in enumerate(passed))==keep[expected]
                semantic+=1
    print('actual activator',steps,'native code bits',len(M),
          'prefix critical on tested degrees',sum(d>=D and steps is not None and steps<=d for d in ds))
# Guard does not waive illegal degree nor code.
assert not O.qcheck(E,O.mark(()),*dummy,nil,ep)
assert O.qcheck(E,O.mark([1]),*dummy,nil,ep)
ct+=2
print('actual candidate states',ep[0],'dense bits',len(E),'unit raw bits',len(F),'actual elapsed',m.t)
print('actual bounded native activations',simct,'outer Q checks',ct,'retained-subset controls',semantic)
