"""Finite mathematical controls for arbitrary candidate test entry and search."""
from pathlib import Path
import random,sys
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full();N=full.N;q=K.q
sid=lambda k:K.ids[('fb',k)]
seal=sid(('verify',('seal',))); left=sid(('verify',('left',))); inleft=sid(('verify',('inleft',)))
outside=sid(('verify',N.tok('outside',cap=0,seen=0))); carry=sid(('carry',))
consume=sid(('consume_start',));consume_body=sid(('consume',));capback=sid(('capback',));status=K.ids[('fb_status',)]
assert (seal,left,inleft,outside,carry)==(14,16,18,20,22)
def cand(w):return {0:2,**{j+1:x for j,x in enumerate(w)},len(w)+1:2}
rng=random.Random(3522);cases=rows=prelude=accept=0
for _ in range(1000):
    F=tuple(rng.randrange(2) for _ in range(rng.randrange(24))) if _%2 else N.encode_formula(
       [[(rng.randrange(8),rng.randrange(2)) for j in range(rng.randrange(5))] for i in range(rng.randrange(5))])
    n=len(F);w=tuple(rng.randrange(2) for _ in range(rng.randrange(15)));ip=rng.randrange(n+2)
    M=N.Machine(F,5,q,K.row);M.s=seal;M.h=ip;M.tapes[2]=cand(w);M.head[2]=len(w)+1
    M.step();assert M.s==left and M.head[2]==len(w) and M.h==ip
    while M.s==left:
        assert M.tapes[2]==cand(w);M.step()
    assert M.s==inleft and M.head[2]==0 and M.h==ip and M.t==len(w)+2
    while M.s==inleft:
        assert M.tapes[2]==cand(w);M.step()
    assert M.s==outside and M.h==1 and M.head[2]==0 and M.t==len(w)+ip+3
    prelude+=M.t
    while M.s not in (q,carry):
        assert M.tapes[2]==cand(w) and M.t<30*(n+len(w)+ip+3);M.step()
    assert (M.s==q)==N.raw_verify(F,w) and M.tapes[2]==cand(w)
    if M.s==carry:assert M.head[2]==1
    cases+=1;rows+=M.t;accept+=M.s==q
print('arbitrary seal-to-test traces',cases,accept,'YES',rows,'rows',prelude,'entry rows',flush=True)
# Full arbitrary paid cap stage transfer for all represented standard
# small cap/remaining counts; tested from historical state8 with
# arbitrary prior input address and candidate width.
cases=rows=paid=spent=0
for s in range(1,14):
 for remaining in range(s+1):
    for width in range(6):
        n=9;F=tuple(rng.randrange(2) for _ in range(n));ip=rng.randrange(n+2)
        w=tuple(rng.randrange(2) for _ in range(width))
        M=N.Machine(F,5,q,K.row);M.s=consume;M.h=ip;M.tapes[2]=cand(w);M.head[2]=width+1
        M.tapes[4]={0:2,**{j:int(j<=remaining) for j in range(1,s+1)},s+1:2};M.head[4]=s+1
        M.step();assert M.s==consume_body and M.head[4]==s
        while M.s in (consume_body,capback):
            assert M.h==ip and M.head[2]==width+1 and M.tapes[2]==cand(w);M.step()
        if remaining:
            assert M.s==seal and M.head[4]==s+1
            assert M.t==2*(s-remaining)+3
            assert all(M.tapes[4].get(j,0)==int(j<remaining) for j in range(1,s+1))
            paid+=1
        else:
            assert M.s==status and M.t==s+2 and M.tapes[0].get(0,0)==0
            spent+=1
        rows+=M.t;cases+=1
print('arbitrary paid cap/remaining controls',cases,paid,'paid',spent,'spent',rows,'rows')
