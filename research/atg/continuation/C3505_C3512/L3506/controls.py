"""Mathematical finite-table carry and successor controls, not an all-model proof."""
from pathlib import Path
from itertools import product
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full(); N=full.N; q=K.q
carry=K.ids[('fb',('carry',))]
toright=K.ids[('fb',('toright',))]
widthstate=K.ids[('fb',('checkwidth',))]
consume=K.ids[('fb',('consume_start',))]
status=K.ids[('fb_status',)]
def cand(w):return {0:2,**{j+1:x for j,x in enumerate(w)},len(w)+1:2}
rng=random.Random(3506)
prefix=steps=normal=grow=exhaust=cases=0
for n in range(11):
    for width in range(n+1):
        for w in product(range(2),repeat=width):
            F=tuple(rng.randrange(2) for _ in range(n)); ip=rng.randrange(n+2)
            # Actual historical finite machine from given arithmetic carry frame.
            M=N.Machine(F,5,q,K.row)
            M.s=carry; M.h=ip; M.head[2]=1; M.head[3]=width
            M.tapes[2]=cand(w); M.tapes[3]={0:2,**{j:1 for j in range(1,n+1)},n+1:2}
            cut=next((j for j,b in enumerate(w) if b==0),width)
            for k in range(cut+1):
                assert M.s==carry and M.h==ip and M.head[2]==k+1
                assert M.tapes[2]==cand((0,)*k+w[k:])
                prefix+=1
                if k<cut:M.step()
            if cut<width:
                M.step()
                assert M.s==toright and M.head[2]==cut+2
                v=sum(x<<j for j,x in enumerate(w))
                expected=tuple(((v+1)>>j)&1 for j in range(width))
                while M.s==toright:
                    assert M.tapes[2]==cand(expected)
                    M.step()
                assert M.s==consume and M.t==width+1
                assert M.head[2]==width+1 and M.head[3]==width
                assert M.tapes[2]==cand(expected)
                normal+=1
            else:
                M.step()
                assert M.s==widthstate and M.head[2]==width+1 and M.head[3]==width+1
                while M.s not in (consume,status):M.step()
                if width<n:
                    assert M.s==consume and M.t==width+3
                    assert M.head[2]==width+2 and M.tapes[2]==cand((0,)*(width+1))
                    grow+=1
                else:
                    assert M.s==status and M.t==width+2 and M.tapes[0][0]==1
                    exhaust+=1
            assert M.h==ip
            steps+=M.t;cases+=1
print("actual old finite-table candidate arithmetic",cases,"cases",normal,"same-width",grow,"grow",exhaust,"exhaust",steps,"rows",prefix,"exact carry prefix frames")
# All other trits/inputs unrestricted, matching the hypotheses of
# literal finite-row certification used by the all-model lemmas.
certs=0
for a,w in product(range(4),product(range(3),repeat=5)):
    t=w[2];d=w[3]
    for s,expected in [(22,(22 if t==1 else 27 if t==0 else 28,
                         0 if t==1 else 1 if t==0 else 2,2 if t!=2 else 1)),
                       (27,(27 if t!=2 else 8,t,2 if t!=2 else 1))]:
        row=K.row(s,a,w)
        assert (row.dest,row.actions[2],row.actions[8],row.actions[5])==(*expected,1)
        if s==22 and t==2:
            assert row.actions[3]==d and row.actions[9]==2
        certs+=1
    if t==2 and d in (1,2):
        row=K.row(28,a,w)
        assert (row.dest,row.actions[2],row.actions[8],row.actions[5])==((35,0,2,1) if d==1 else (5,2,1,1))
        if d==2:assert row.actions[0]==1
        certs+=1
    if t==0:
        row=K.row(35,a,w)
        assert (row.dest,row.actions[2],row.actions[8],row.actions[5])==(8,2,1,1)
        certs+=1
print("finite literal row family checks",certs)
