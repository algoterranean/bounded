"""Actual original integrated O width echo and first nonempty candidate growth."""
from pathlib import Path
from itertools import product
import runpy
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
# All actual old verifier states (not just first prefix), all cap states,
# rewleft, checkwidth,newmarker preserve width head/cells.
states=[i for i,s in enumerate(K.states) if s[0]=='fb' and s[1][0]=='verify']
states=sorted(set(states+[8,10,12,28,33,35]))
checks=0
for s,a,w in product(states,range(4),product(range(3),repeat=5)):
    r=sc(s,a,w)
    assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in (3,9)]==[w[3],1]
    checks+=1
print('actual width echo/stay rows',checks,'states',len(states),flush=True)
checks=0
for a,w0,w1,w4 in product(range(4),range(3),range(3),range(3)):
    r=sc(28,a,(w0,w1,2,1,w4))
    assert val(raw[rowaddr(r):rowaddr(r)+b])==35
    assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(2,8,5)]==[0,2,1];checks+=1
for a,w0,w1,w3,w4 in product(range(4),range(3),range(3),range(3),range(3)):
    r=sc(35,a,(w0,w1,0,w3,w4))
    assert val(raw[rowaddr(r):rowaddr(r)+b])==8
    assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(2,8,5)]==[2,1,1];checks+=1
print('actual two selected width-grow row families',checks,flush=True)
fixtures=[[[]],[[],[(0,1)]]]+[[[(var,sign)]] for var in range(24)for sign in(0,1)]+[[[(var,sign),(var+1,1-sign)], []] for var in range(12)for sign in(0,1)]
steps=0
for clauses in fixtures:
    F=N.encode_formula(clauses);n=len(F)
    M=N.Machine(F,5,q,K.row)
    t0=2*n+6
    for _ in range(t0):M.step()
    assert M.s==8 and M.head[3]==0 and M.tapes[3]=={0:2,**{i:1 for i in range(1,n+1)},n+1:2}
    original=M.tapes[3].copy()
    while M.s!=22:
        M.step()
        assert M.head[3]==0 and M.tapes[3]==original
        assert M.t<=3*n+26
    M.step()
    assert M.s==28 and M.head[3]==1 and M.tapes[3]==original
    assert M.head[2]==1 and M.tapes[2]=={0:2,1:2}
    M.step()
    assert M.s==35 and M.head[2]==2 and M.tapes[2]=={0:2,1:0}
    M.step()
    assert M.s==8 and M.head[2]==2 and M.tapes[2]=={0:2,1:0,2:2}
    assert M.head[3]==1 and M.tapes[3]==original
    assert M.head[4]==2 and M.tapes[4].get(1,0)==0
    assert M.t==3*n+13+(9 if not clauses[0]else 16)
    steps+=M.t-t0
print('actual initial width preserved and first candidate grown',len(fixtures),'physical post-width steps',steps,flush=True)
# Exact stroke/end row families on a genuine nonempty candidate bit.
# For each original stroke state, each bit, test actual third-bit flags.
checks=macros=0
for s0,st in enumerate(K.states):
    if st[0]!='fb' or st[1][0]!='verify':continue
    old=st[1][1]
    if len(old)!=8 or old[:2]!=('tok','stroke') or old[-2:]!=(0,0):continue
    _,_,sg,hit,cap,seen,_,_=old
    for tr,last in product((0,1),(1,2)):
        s=s0
        for step,a in enumerate((2,1,last)):
            rr=K.row(s,a,(0,0,tr,0,0));dst=rr.dest
            assert rr.actions[2]==tr and rr.actions[8]==(2 if step==2 else 1) and rr.actions[5]==2
            for w0,w1,w3,w4 in product(range(3),repeat=4):
                r=sc(s,a,(w0,w1,tr,w3,w4))
                assert val(raw[rowaddr(r):rowaddr(r)+b])==dst
                assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(2,8,5)]==[tr,(2 if step==2 else 1),2]
                checks+=1
            s=dst
        if last==1:assert s==s0
        else:assert K.states[s]==('fb',('verify',('cap',int(hit or tr==sg),cap,seen)))
        macros+=1
print('actual nonempty stroke/end macro families',macros,'rows',checks,flush=True)
# Complete local scanner for small actual CNFs/witness words (not whole
# integrated O from blank). Observes actual physical acceptance/reject.
passes=rows=0
forms=[[],[[]],*[ [[(v,s)]] for v in range(4) for s in(0,1)],*[ [[(0,s),(1,t)],[(2,u)]]for s,t,u in product((0,1),repeat=3)]]
for form in forms:
    F=N.encode_formula(form)
    for c in range(5):
        for witness in product((0,1),repeat=c):
            M=N.Machine(F,5,q,K.row); M.s=20;M.h=1
            M.tapes[2]={0:2,**{i+1:x for i,x in enumerate(witness)},c+1:2}
            while M.s not in (22,33,q):
                M.step();assert M.t<10000
            assert (M.s==q)==bool(N.raw_verify(F,witness))
            passes+=1;rows+=M.t
print('actual complete local verifier fixtures',passes,'physical rows',rows,flush=True)
checks=0
for s,st in enumerate(K.states):
    if st[0]!='fb' or st[1][0]!='verify':continue
    old=st[1][1]
    if old[0] not in ('cap','rew'):continue
    for tr in range(3):
        if old[0]=='cap':
            _,hit,cap,seen=old;dst=K.ids[('fb',('verify',N.rewind(0,hit,int(cap or tr==2),seen)))];mv=0
        else:
            _,sg,hit,cap,seen=old
            dst=K.ids[('fb',('verify',N.tok('inside',hit=hit,cap=cap,seen=seen)))] if tr==2 else s
            mv=1 if tr==2 else 0
        for a,w0,w1,w3,w4 in product(range(4),range(3),range(3),range(3),range(3)):
            r=sc(s,a,(w0,w1,tr,w3,w4))
            assert val(raw[rowaddr(r):rowaddr(r)+b])==dst
            assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(2,8,5)]==[tr,mv,1]
            checks+=1
print('actual full capcheck and rewind flag rows',checks,flush=True)
