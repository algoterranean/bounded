"""Actual integrated O rightward restore invariant at every physical row."""
from pathlib import Path
import sys,itertools,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full as F
N=F.N; K=F.Full()
S=K.ids[('fb_restore',)];Z=K.ids[('fb_backmeta',)]
tab={};checks=0
for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
    r=K.row(S,a,w);tab[S,a,w]=r
    if w[4]==2:
        assert r.dest==Z and r.actions[4]==2 and r.actions[10]==0
    else:
        assert r.dest==S and r.actions[4]==1 and r.actions[10]==2
    assert r.actions[:4]==w[:4] and r.actions[5:10]==(1,)*5
    checks+=1
print('actual restore row table all scans',checks,'states',S,Z,flush=True)
rng=random.Random(3346); count=rows=0
for s in range(0,65):
    vals=list(itertools.product((0,1),repeat=s)) if s<7 else [tuple(rng.randrange(2)for _ in range(s)) for _ in range(10)]
    for original in vals:
        M=N.Machine((0,1,1,0),5,K.q,lambda z,a,w:tab[z,a,w])
        M.s=S;M.tapes[4]={0:2,s+1:2,**{j+1:v for j,v in enumerate(original)}};M.head[4]=1
        for j in range(4):
            M.head[j]=rng.randrange(4);M.tapes[j]={M.head[j]:rng.randrange(3),5:rng.randrange(3)}
        saved=[t.copy()for t in M.tapes[:4]]; heads=M.head[:4]
        for k in range(s+1):
            assert M.s==S and M.head[4]==k+1 and M.t==k
            assert all(M.tapes[4].get(j+1,0)==1 for j in range(k))
            assert all(M.tapes[4].get(j+1,0)==original[j]for j in range(k,s))
            assert M.tapes[4][0]==2 and M.tapes[4][s+1]==2
            rows+=1
            M.step()
        assert M.s==Z and M.head[4]==s and M.t==s+1
        assert all(M.tapes[4].get(j+1,0)==1 for j in range(s))
        assert M.tapes[4][0]==2 and M.tapes[4][s+1]==2
        assert M.head[:4]==heads 
        assert all(all(M.tapes[j].get(p,0)==saved[j].get(p,0)for p in set(M.tapes[j])|set(saved[j]))for j in range(4))
        count+=1
print('actual restore full rightward traces',count,'physical invariant rows',rows,flush=True)
