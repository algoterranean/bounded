"""Actual A3326 clock microstates, all scan values and physical unary slots."""
from pathlib import Path
import sys,itertools
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3321_C3328/A3326'))
import interp as I
N=I.N
K=I.Fixed()
cnt=0; table={}
for st in [('start',),('clock',),('clockback',)]:
    z=K.ids[st]
    for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
        r=K.row(z,a,w);table[z,a,w]=r
        if st==('clock',):
            if w[4]==0:
                assert r.dest==z and r.actions[4]==0 and r.actions[10]==0
            elif w[4]==1:
                assert r.dest==K.ids[('clockback',)] and r.actions[4]==0 and r.actions[10]==2
            else:
                assert r.dest==K.q+1
            assert r.actions[:4]==w[:4] and r.actions[5:10]==(1,)*5
        elif st==('start',):
            assert r.dest==K.ids[('clock',)] and r.actions[4]==w[4] and r.actions[10]==0
        else:
            if w[4]!=2:
                assert r.dest==z and r.actions[4]==w[4] and r.actions[10]==2
            elif w[3]==2:
                assert r.dest==K.ids[('statecheck',)] and r.actions[9:11]==(2,2)
            else:assert r.dest==K.q+1
        cnt+=1
print('actual fixed A3326 clock/start/back all scan rows',cnt,'state ids',tuple(K.ids[x]for x in [('start',),('clock',),('clockback',),('statecheck',)]),flush=True)
# Physical run from genuine stage loader at arbitrary bounded cap and
# number remaining slots. Stop before source row parser executes.
F=N.encode_formula([[(0,1)]])
code=I.expanded(N.constant_output([1]))
checks=0
for c in range(14):
    for k in range(c+1):
        M=N.Machine(F,5,K.q,lambda z,a,w:table[z,a,w])
        M.tapes[2][0]=2;M.head[2]=1
        M.tapes[3]=dict(enumerate(code));M.head[3]=0
        M.tapes[4]={0:2,**{i:1 for i in range(1,k+1)},c+1:2};M.head[4]=c+1
        while M.s not in (K.q+1,K.ids[('statecheck',)]):
            M.step()
            assert M.t<=2*c+5
        if k:
            assert M.t==2*(c-k)+3
            assert M.s==K.ids[('statecheck',)] and M.head[4]==c+2 and M.head[3]==1
            assert all(M.tapes[4].get(i,0)==int(i<k)for i in range(1,c+1))
        else:
            assert M.s==K.q+1 and M.t==c+2
            assert all(M.tapes[4].get(i,0)==0 for i in range(1,c+1))
        assert M.tapes[4][0]==M.tapes[4][c+1]==2
        assert M.tapes[0]=={} or not any(M.tapes[0].values())
        assert M.tapes[1]=={} or not any(M.tapes[1].values())
        assert M.h==0 and M.head[2]==1 and M.tapes[2][0]==2
        checks+=1
print('actual clock microstage physical cap/count/slot tests',checks,flush=True)
cont=('skipdest','block',36);rd=I.read(cont)
token_states=[rd,('low',0,cont),('low',1,cont)]
toktab={};nrows=0
for st in token_states:
    zid=K.ids[st]
    for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
        r=K.row(zid,a,w);toktab[zid,a,w]=r;nrows+=1
        if w[3] in (0,1):
            assert r.actions[3]==w[3] and r.actions[9]==2
        else:assert r.dest==K.q+1
tokchecks=0
for a,b in itertools.product((0,1),repeat=2):
    M=N.Machine((),5,K.q,lambda z,a,w:toktab[z,a,w])
    M.s=K.ids[rd];M.tapes[3]={0:2,1:a,2:b,3:2};M.head[3]=1
    M.step();M.step()
    assert M.head[3]==3 and all(M.tapes[3][i]==v for i,v in enumerate([2,a,b,2]))
    t=2*a+b
    want=K.ids[I.read(cont)] if t==1 else K.ids[I.read(('skipact','block',36,0))] if t==2 else K.q+1
    assert M.s==want
    tokchecks+=1
print('actual code read/low selected all scan rows and two-read controls',nrows,tokchecks,flush=True)
