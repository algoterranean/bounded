"""Finite mathematical controls for actual verifier first-exit."""
from pathlib import Path
import sys,random
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full();N=full.N;q=K.q
seal=K.ids[('fb',('verify',('seal',)))];left=K.ids[('fb',('verify',('left',)))];carry=K.ids[('fb',('carry',))]
active={j for j,st in enumerate(K.states) if st[0]=='fb' and
 ((st[1][0]=='verify' and st[1]!=('verify',('seal',))) or st[1][0]=='rewleft')}
exits={carry,q}
assert left in active and seal not in active
cnt=0
for s in sorted(active):
 for a,w in product(range(4),product(range(3),repeat=5)):
    row=K.row(s,a,w)
    assert row.dest in active|exits
    assert tuple(row.actions[:5])==w
    assert all(row.actions[6+j]==1 for j in (0,1,3,4))
    cnt+=1
print('actual literal verifier closure and all-work-tape quiet rows',len(active),'states',cnt,'rows',flush=True)
rng=random.Random(3538);runs=rows=yes=no=0
for _ in range(1200):
    F=tuple(rng.randrange(2) for _ in range(rng.randrange(42))) if _%2 else N.encode_formula(
      [[(rng.randrange(8),rng.randrange(2)) for j in range(rng.randrange(5))] for i in range(rng.randrange(6))])
    n=len(F);width=rng.randrange(14);w=tuple(rng.randrange(2) for j in range(width));ip=rng.randrange(n+2)
    M=N.Machine(F,5,q,K.row);M.s=seal;M.h=ip
    candidate={0:2,**{j+1:x for j,x in enumerate(w)},width+1:2}
    M.tapes[2]=candidate.copy();M.head[2]=width+1
    tape0={0:rng.randrange(2)}; M.tapes[0]=tape0.copy()
    tape1={0:1,1:0,2:1};M.tapes[1]=tape1.copy();M.head[1]=1
    tape3={0:2,**{j:1 for j in range(1,n+1)},n+1:2};M.tapes[3]=tape3.copy();M.head[3]=min(width,n)
    tape4={0:2,1:1,2:1,3:0,4:2};M.tapes[4]=tape4.copy();M.head[4]=4
    heads0=M.head.copy();M.step();assert M.s==left
    while M.s not in exits:
        assert M.s in active
        assert M.tapes==[tape0,tape1,candidate,tape3,tape4]
        assert all(M.head[j]==heads0[j] for j in (0,1,3,4))
        assert M.t<40*(n+width+ip+4)
        M.step()
    assert M.tapes==[tape0,tape1,candidate,tape3,tape4]
    assert all(M.head[j]==heads0[j] for j in (0,1,3,4))
    assert (M.s==q)==N.raw_verify(F,w)
    if M.s==carry:assert M.head[2]==1
    runs+=1;rows+=M.t;yes+=M.s==q;no+=M.s==carry
print('actual arbitrary verifier first-exit traces',runs,yes,'YES',no,'carry',rows,'physical rows')
