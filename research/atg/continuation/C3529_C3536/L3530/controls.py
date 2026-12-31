"""Finite mathematical controls on actual historical cap and bounded stage."""
from pathlib import Path
from itertools import product
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full();N=full.N;q=K.q
sid=lambda k:K.ids[('fb',k)]
consume=sid(('consume_start',)); spend=sid(('consume',)); ret=sid(('capback',))
seal=sid(('verify',('seal',)));status=K.ids[('fb_status',)]
assert (consume,spend,ret,seal,status)==(8,10,12,14,5)
def cand(w):return {0:2,**{j+1:x for j,x in enumerate(w)},len(w)+1:2}
rng=random.Random(3530);rows=paid=spent=cases=0
# Full actual cap envelope, at arbitrary legal candidate width,
# previous input position, cap remaining and consumed suffix.
for s in range(1,24):
    for r in range(s+1):
        for width in range(6):
            n=9;F=tuple(rng.randrange(2) for _ in range(n));ip=rng.randrange(n+2)
            w=tuple(rng.randrange(2) for _ in range(width))
            M=N.Machine(F,5,q,K.row);M.s=consume; M.h=ip
            M.tapes[2]=cand(w); M.head[2]=width+1
            W={0:2,**{j:1 for j in range(1,n+1)},n+1:2};M.tapes[3]=W.copy();M.head[3]=width
            M.tapes[4]={0:2,**{j:int(j<=r) for j in range(1,s+1)},s+1:2};M.head[4]=s+1
            M.tapes[0]={0:0};M.head[0]=0
            while M.s in (consume,spend,ret):
                assert M.h==ip and M.head[2]==width+1 and M.tapes[2]==cand(w)
                assert M.head[3]==width and M.tapes[3]==W
                assert M.head[0]==0 and M.tapes[0].get(0,0)==0
                M.step()
            assert M.h==ip and M.head[2]==width+1 and M.tapes[2]==cand(w)
            assert M.head[3]==width and M.tapes[3]==W
            assert M.head[0]==0 and M.tapes[0].get(0,0)==0
            if r:
                assert M.s==seal and M.t==2*(s-r)+3 and M.head[4]==s+1
                assert M.tapes[4]=={0:2,**{j:int(j<r) for j in range(1,s+1)},s+1:2}
                paid+=1
            else:
                assert M.s==status and M.t==s+2 and M.head[4]==0
                assert M.tapes[4]=={0:2,**{j:0 for j in range(1,s+1)},s+1:2}
                spent+=1
            rows+=M.t;cases+=1
print('actual arbitrary cap envelope',cases,paid,'paid',spent,'spent',rows,'rows',flush=True)
# Actual bounded fallback test coverage for arbitrary paid cap.
# Every actual seal row is a single paid candidate test, whose
# marked integer must equal its 1-based ordinal. Status0 means
# paid cap exhausted before testing next candidate.
cases=rows=checks=yes=complete=partial=0
for _ in range(650):
    if _%2:
        F=tuple(rng.randrange(2) for _ in range(rng.randrange(13)))
    else:
        F=N.encode_formula([[(rng.randrange(4),rng.randrange(2)) for j in range(rng.randrange(4))]
                            for i in range(rng.randrange(4))])
    n=len(F);s=rng.randrange(1,35);cutoff=(1<<(n+1))-1
    M=N.Machine(F,5,q,K.row);M.s=sid(('start',));M.h=0
    M.tapes[4]={0:2,**{j:1 for j in range(1,s+1)},s+1:2};M.head[4]=s+1
    tested=[]
    while M.s not in (q,q+1,status):
        if M.s==seal:
            w=M.head[3];a=tuple(M.tapes[2].get(j+1,0) for j in range(w))
            assert M.head[2]==w+1 and M.tapes[2][0]==2 and M.tapes[2][w+1]==2
            x=(1<<w)+sum(v<<j for j,v in enumerate(a))
            assert x==len(tested)+1
            tested.append(a)
            assert sum(M.tapes[4].get(j,0) for j in range(1,s+1))==s-len(tested)
        assert M.t<80_000
        M.step()
    if M.s==q:
        yes+=1;assert N.raw_verify(F,tested[-1]) and not any(N.raw_verify(F,w) for w in tested[:-1])
    elif M.s==status and M.tapes[0].get(0,0)==1:
        complete+=1;assert len(tested)==cutoff and not any(N.raw_verify(F,w) for w in tested)
        M.step();assert M.s==q+1
    else:
        assert M.s==status and M.tapes[0].get(0,0)==0
        partial+=1;assert len(tested)==s and s<cutoff and not any(N.raw_verify(F,w) for w in tested)
    checks+=len(tested);rows+=M.t;cases+=1
print('actual arbitrary bounded fallback coverage',cases,yes,'YES',complete,'all exhausted',partial,'cap spent',checks,'tested ordinals',rows,'rows',flush=True)
