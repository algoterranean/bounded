"""Actual full integrated O internally variable candidate rewind and stroke-run behavior."""
from pathlib import Path
from itertools import product
import runpy,random
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
rng=random.Random(3434)
caps=rows=strokes=strokeRows=0
capStates=[]
for s,st in enumerate(K.states):
    if st[0]=='fb' and st[1][0]=='verify' and st[1][1][0]=='cap':
        capStates.append((s,st[1][1]))
for s,(_,hit,cap,seen) in capStates:
    for width in (0,1,2,3,5,10,29,61,123):
        w=tuple(rng.randrange(2)for _ in range(width));cells={0:2,**{i+1:x for i,x in enumerate(w)},width+1:2}
        for length in range(width+1):
            F=tuple(rng.randrange(2)for _ in range(13))
            M=N.Machine(F,5,q,K.row);M.s=s;M.h=rng.randrange(len(F)+2)
            M.head[2]=length+1;M.tapes[2]=cells.copy();ip=M.h
            M.step()
            newcap=int(cap or length==width)
            rewind=K.ids[('fb',('verify',N.rewind(0,hit,newcap,seen)))]
            assert M.s==rewind and M.head[2]==length and M.h==ip and M.tapes[2]==cells
            for k in range(length):
                M.step()
                assert M.s==rewind and M.head[2]==length-k-1 and M.h==ip and M.tapes[2]==cells
            M.step()
            assert M.s==K.ids[('fb',('verify',N.tok('inside',hit=hit,cap=newcap,seen=seen)))]
            assert M.head[2]==0 and M.tapes[2]==cells and M.t==length+2 and M.h==ip
            caps+=1;rows+=M.t
print('actual cap-to-rewind complete arbitrary-length fixtures',caps,'physical rows',rows,'cap-state count',len(capStates),flush=True)
for s,st in enumerate(K.states):
    if st[0]!='fb' or st[1][0]!='verify':continue
    S=st[1][1]
    if len(S)!=8 or S[:2]!=('tok','stroke') or S[-2:]!=(0,0):continue
    _,_,sg,hit,cap,seen,_,_=S
    for width in (1,2,3,7,17,40,79):
        w=tuple(rng.randrange(2)for _ in range(width));cells={0:2,**{i+1:x for i,x in enumerate(w)},width+1:2}
        for h in range(1,width+1):
            for end in set((h,width,min(width,h+3))):
                l=end-h
                F=(1,0,0)*l+(1,0,1)
                M=N.Machine(F,5,q,K.row);M.s=s;M.h=1;M.head[2]=h;M.tapes[2]=cells.copy()
                for k in range(l):
                    for _ in range(3):M.step()
                    assert M.s==s and M.head[2]==h+k+1 and M.h==1+3*(k+1) and M.tapes[2]==cells
                for _ in range(3):M.step()
                newhit=int(hit or w[end-1]==sg)
                assert K.states[M.s]==('fb',('verify',('cap',newhit,cap,seen)))
                assert M.head[2]==end+1 and M.h==len(F)+1 and M.tapes[2]==cells
                for _ in range(end+2):M.step()
                newcap=int(cap or end==width)
                assert K.states[M.s]==('fb',('verify',N.tok('inside',hit=newhit,cap=newcap,seen=seen)))
                assert M.head[2]==0 and M.tapes[2]==cells and M.h==len(F)+1
                assert M.t==3*(l+1)+end+2
                strokes+=1;strokeRows+=M.t
print('actual full stroke-run/end/cap/rewind fixtures',strokes,'physical rows',strokeRows,flush=True)
