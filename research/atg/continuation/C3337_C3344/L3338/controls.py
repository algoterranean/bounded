"""Actual integrated O stage growth and fallback restoration physical row tests."""
from pathlib import Path
import sys,itertools
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full as F
N=F.N
K=F.Full()
labels=[('scanmeta',False),('growsep',),('growback',),('fb_restore',),('fb_backmeta',)]
tab={}; count=0
for st in labels:
    z=K.ids[st]
    for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
        row=K.row(z,a,w);tab[z,a,w]=row;count+=1
        if st==('scanmeta',False) and w[4]==2:
            assert row.dest==K.ids[('growsep',)] and row.actions[4]==1 and row.actions[10]==2
        elif st==('growsep',):
            assert row.dest==K.ids[('growback',)] and row.actions[4]==2 and row.actions[10]==0
        elif st==('growback',):
            if w[4]!=2:
                assert row.dest==z and row.actions[4]==1 and row.actions[10]==0
            else:assert row.dest==K.ids[('clear0right','grow')] and row.actions[4]==2 and row.actions[10]==2
        elif st==('fb_restore',):
            if w[4]!=2:
                assert row.dest==z and row.actions[4]==1 and row.actions[10]==2
            else:assert row.dest==K.ids[('fb_backmeta',)] and row.actions[4]==2 and row.actions[10]==0
        elif st==('fb_backmeta',):
            if w[4]!=2:
                assert row.dest==z and row.actions[4]==w[4] and row.actions[10]==0
            else:assert row.dest==K.ids[('fb_inputback',)] and row.actions[4]==2 and row.actions[10]==2
print('actual integrated O growth/restore all selected scan rows',count,'ids',tuple(K.ids[x]for x in labels),flush=True)
nc=0
for s in range(1,65):
    M=N.Machine((),5,K.q,lambda z,a,w:tab[z,a,w])
    M.s=K.ids[('scanmeta',False)];M.tapes[4]={0:2,s+1:2};M.head[4]=s+1
    while M.s!=K.ids[('clear0right','grow')]:
        M.step();assert M.t<=s+4
    assert M.t==s+4 and M.head[4]==1
    assert M.tapes[4][0]==M.tapes[4][s+2]==2
    assert all(M.tapes[4].get(i,0)==1 for i in range(1,s+2))
    nc+=1
print('actual stage growth physical traces',nc,flush=True)
nc=0
for s in range(1,33):
    for k in range(s+1):
        M=N.Machine((),5,K.q,lambda z,a,w:tab[z,a,w])
        M.s=K.ids[('fb_restore',)];M.tapes[4]={0:2,s+1:2,**{i:1 for i in range(k+1,s+1)}};M.head[4]=1
        while M.s!=K.ids[('fb_inputback',)]:
            M.step();assert M.t<=2*s+2
        assert M.t==2*s+2 and M.head[4]==1
        assert M.tapes[4][0]==M.tapes[4][s+1]==2
        assert all(M.tapes[4].get(i,0)==1 for i in range(1,s+1))
        nc+=1
print('actual fallback restoration full slot traces',nc,flush=True)
