"""Actual native complete clauses, exact physical literal and Boolean flag recurrence."""
from pathlib import Path
from itertools import product
import runpy,random
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
rng=random.Random(3442)
# Actual all outside opening, inside sign and closing, first mandatory
# stroke transitions. Selected candidate origin sentinel2. Full literal
# run/end/cap and rewind families checked in previous L3434/L3426.
macros=checks=0
for s0,st in enumerate(K.states):
    if st[0]!='fb' or st[1][0]!='verify':continue
    S=st[1][1]
    if len(S)!=8 or S[0]!='tok' or S[-2:]!=(0,0):continue
    _,mode,sg,hit,cap,seen,_,_=S
    cases=[]
    if mode=='outside':cases=[(0,N.tok('inside',cap=cap,seen=1),1,2)]
    if mode=='inside':
        cases=[(1,N.tok('outside',cap=cap,seen=seen) if hit else None,1 if hit else 2,2 if hit else 1),
               (2,N.tok('first',1,hit,cap,seen),1,2),(3,N.tok('first',0,hit,cap,seen),1,2)]
    if mode=='first':cases=[(4,N.tok('stroke',sg,hit,cap,seen),2,2)]
    for token,expected,mv,im in cases:
        s=s0
        for k,bit in enumerate(N.bits(token,3)):
            a=bit+1;r0=K.row(s,a,(0,0,2,0,0));dst=r0.dest
            for w0,w1,w3,w4 in product(range(3),repeat=4):
                r=sc(s,a,(w0,w1,2,w3,w4))
                assert val(raw[rowaddr(r):rowaddr(r)+b])==dst
                assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(2,8,5)]==[2,mv if k==2 else 1,im if k==2 else 2]
                checks+=1
            s=dst
        assert K.states[s]==(('fb',('carry',)) if expected is None else ('fb',('verify',expected)))
        macros+=1
print('actual opening/sign/first-stroke/closing families',macros,'serialized rows',checks,flush=True)
# Whole local verifier on actual raw formulas and supplied physical
# candidate; check every literal boundary and clause hit/cap.
tests=clauses=litcnt=rows=reject=accept=0
fixtures=[]
for width in (1,2,3,8,20,47,100):
    for _ in range(90):
        w=tuple(rng.randrange(2) for i in range(width))
        cs=[]
        for _ in range(rng.randrange(1,7)):
            c=[(rng.randrange(width),rng.randrange(2)) for _ in range(rng.randrange(0,10))]
            cs.append(c)
        fixtures.append((w,cs))
    # Planted true each clause, both signs, max-width sometimes reached.
    for _ in range(25):
        w=tuple(rng.randrange(2) for i in range(width))
        cs=[]
        for _ in range(rng.randrange(1,7)):
            v=rng.randrange(width);cs.append([(v,w[v])]+[(rng.randrange(width),rng.randrange(2)) for _ in range(rng.randrange(0,8))])
        fixtures.append((w,cs))
for w,cs in fixtures:
    F=N.encode_formula(cs);width=len(w);cells={0:2,**{i+1:x for i,x in enumerate(w)},width+1:2}
    M=N.Machine(F,5,q,K.row);M.s=20;M.h=1;M.tapes[2]=cells.copy()
    cap=0;seen=0;failed=False
    for C in cs:
        assert K.states[M.s]==('fb',('verify',N.tok('outside',cap=cap,seen=seen)))
        for _ in range(3):M.step()
        seen=1;hit=0
        assert K.states[M.s]==('fb',('verify',N.tok('inside',hit=hit,cap=cap,seen=seen)))
        assert M.head[2]==0 and M.tapes[2]==cells
        for v,sg in C:
            i,ip=M.t,M.h
            for _ in range(4*v+12):M.step()
            hit=int(hit or w[v]==sg);cap=int(cap or v+1==width)
            assert K.states[M.s]==('fb',('verify',N.tok('inside',hit=hit,cap=cap,seen=seen)))
            assert M.h==ip+3*(v+3) and M.t==i+4*v+12 and M.head[2]==0 and M.tapes[2]==cells
            litcnt+=1
        ip=M.h
        for _ in range(3):M.step()
        clauses+=1
        if hit:
            assert K.states[M.s]==('fb',('verify',N.tok('outside',cap=cap,seen=seen)))
            assert M.h==ip+3 and M.head[2]==0
        else:
            assert K.states[M.s]==('fb',('carry',)) and M.h==ip+2 and M.head[2]==1
            failed=True;break
    if not failed:
        M.step()
        assert M.s==q if cap else K.states[M.s]==('fb',('carry',))
    assert (M.s==q)==bool(N.raw_verify(F,w))
    accept+=int(M.s==q);reject+=int(M.s!=q)
    rows+=M.t;tests+=1
print('actual local full clause recurrence tests',tests,'clauses',clauses,'literals',litcnt,'rows',rows,'YES',accept,'fallback',reject,flush=True)
checks=0
for s,st in enumerate(K.states):
    if st[0]!='fb' or st[1][0]!='verify':continue
    S=st[1][1]
    if len(S)!=8 or S[:2]!=('tok','outside') or S[-2:]!=(0,0) or S[5]!=1:continue
    cap=S[4]
    for w0,w1,w3,w4 in product(range(3),repeat=4):
        r=sc(s,3,(w0,w1,2,w3,w4))
        expect=q if cap else K.ids[('fb',('carry',))]
        assert val(raw[rowaddr(r):rowaddr(r)+b])==expect
        assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(2,8,5)]==[2,1 if cap else 2,1]
        checks+=1
print('actual seen outside final-marker rows',checks,flush=True)
