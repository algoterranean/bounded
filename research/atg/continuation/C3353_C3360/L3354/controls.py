"""Actual full integrated O restore+return unchanged stage-tape fixture."""
from pathlib import Path
import sys,itertools,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full as F
N=F.N; K=F.Full()
S=K.ids[('fb_restore',)];B=K.ids[('fb_backmeta',)];O=K.ids[('fb_inputback',)]
assert (S,B,O)==(15,17,19)
tab={};count=0
for st in (S,B):
    for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
        r=K.row(st,a,w);tab[st,a,w]=r;count+=1
        if st==S:
            if w[4]==2:assert (r.dest,r.actions[4],r.actions[10])==(B,2,0)
            else:assert (r.dest,r.actions[4],r.actions[10])==(S,1,2)
        if st==B:
            assert r.actions[4]==w[4]
            if w[4]==2:assert (r.dest,r.actions[10])==(O,2)
            else:assert (r.dest,r.actions[10])==(B,0)
        assert r.actions[:4]==w[:4] and r.actions[5:10]==(1,)*5
print('exact integrated O full restore/back rows',count,'states',S,B,O,flush=True)
rng=random.Random(3354); count=rows=backrows=0
for s in range(65):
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
            rows+=1;M.step()
        for k in range(s+1):
            assert M.s==B and M.head[4]==s-k and M.t==s+1+k
            assert all(M.tapes[4].get(j+1,0)==1 for j in range(s))
            assert M.tapes[4][0]==2 and M.tapes[4][s+1]==2
            backrows+=1;M.step()
        assert M.s==O and M.head[4]==1 and M.t==2*s+2
        assert all(M.tapes[4].get(j+1,0)==1 for j in range(s))
        assert M.tapes[4][0]==2 and M.tapes[4][s+1]==2
        assert M.head[:4]==heads 
        assert all(all(M.tapes[j].get(p,0)==saved[j].get(p,0)for p in set(M.tapes[j])|set(saved[j]))for j in range(4))
        count+=1
print('whole physical restore+rewind phases',count,'forward rows',rows,'backward rows',backrows,flush=True)
