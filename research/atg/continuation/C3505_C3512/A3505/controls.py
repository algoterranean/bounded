from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/D3348'),str(R/'C3345_C3352/A3345')]
import indexed_kernel as K
from rect import Rect,S,N
q=2
rows=[]
for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
    rows.append(N.Row(1-s,tuple((x+a+j+s)%3 for j,x in enumerate(w))+(2,)+tuple((s+j+a)%3 for j in range(5))))
E=N.serialize(rows,q,5)
C=K.IndexedKernel(E); X=Rect(C,K)
def literal(s,a,w):
    bs=X.row_bits(N.scan_index(s,a,w)); val=lambda bits:int(''.join(map(str,bits)),2)
    return N.Row(val(bs[:X.b]),tuple(val(bs[X.b+2*j:X.b+2*j+2])for j in range(6)))
mixed=physical_mixed=old_cols_blank=0
cases=scans=retained=payloads=appends=rewinds=reads=inspections=misses=readrows=readrew=choices=writes=writeinspections=moves=clamps=sets=writererew=0
for QUERY,offset in product(((),(0,1),(1,0,0,1)),(0,3,8)):
    src=N.Machine(QUERY,5,q,lambda s,a,w:C.rows[N.scan_index(s,a,w)])
    P=N.Machine((1,),2,X.q,literal)
    payload=(1,)*offset+(2,)+QUERY+(2,)
    P.tapes[1]=dict(enumerate(payload));P.head[1]=offset
    P.s=S+C.encode_core(K.START);P.out=[1,0,1,1,0]
    for _ in range(33):P.step()
    assert C.decode_core(P.s-S)==('core','L',('boundary',0))
    for k in range(7):
        assert P.head[0]==0 and P.head[1]==offset+src.h
        before=dict(P.tapes[0]);side='L' if src.h==0 else 'R' if src.h==len(QUERY)+1 else 'D'
        stop=1+15*(k+1)
        prev_count=scans+appends+rewinds
        z=C.decode_core(P.s-S);assert z==('core',side,('boundary',src.s))
        P.step()
        for pos in range(1,stop+1):
            assert P.head[0]==pos and C.decode_core(P.s-S)==('core',side,('right',src.s))
            assert {i:v for i,v in P.tapes[0].items()if v}=={i:v for i,v in before.items()if v}
            assert P.head[1]==offset+src.h and tuple(P.tapes[1].get(i,0)for i in range(len(payload)))==payload
            assert P.out==[1,0,1,1,0]
            scans+=1;retained+=stop+1;payloads+=len(P.out)
            P.step()
        assert P.head[0]==stop+1 and C.decode_core(P.s-S)==('core',side,('append',src.s,1))
        assert not P.tapes[0][stop]
        assert all(P.tapes[0].get(i,0)==before.get(i,0)for i in range(stop))
        for slot in range(1,16):
            assert P.head[0]==stop+slot
            assert C.decode_core(P.s-S)==('core',side,('append',src.s,slot))
            assert P.tapes[0].get(stop+slot,0)==0
            P.step();appends+=1
        newend=stop+15
        assert P.head[0]==newend-1 and P.tapes[0][newend]==2
        expected=dict(before);expected[stop]=0;expected[newend]=2
        assert all(P.tapes[0].get(i,0)==expected.get(i,0)for i in range(newend+1))
        for pos in reversed(range(newend)):
            assert P.head[0]==pos
            assert C.decode_core(P.s-S)==('core',side,('rew',('beginread',src.s,0,())))
            assert all(P.tapes[0].get(i,0)==expected.get(i,0)for i in range(newend+1))
            assert P.head[1]==offset+src.h and tuple(P.tapes[1].get(i,0)for i in range(len(payload)))==payload
            assert P.out==[1,0,1,1,0]
            P.step();rewinds+=1
        assert P.head[0]==0 and C.decode_core(P.s-S)==('core',side,('beginread',src.s,0,()))
        assert 1+scans+appends+rewinds-prev_count==2*newend+1
        # Five actual read/seek paths, each marker inspection after
        # exactly 16 rows/column, preserving the grown grid.
        acc=()
        for track in range(5):
            assert C.decode_core(P.s-S)==('core',side,('beginread',src.s,track,acc))
            assert P.head[0]==0
            col=src.head[track]; trit=src.tapes[track].get(col,0)
            elapsed=0
            for c in range(col+1):
                budget=(3*track+4) if c==0 else 16
                for _ in range(budget):P.step();elapsed+=1;readrows+=1
                assert C.decode_core(P.s-S)==('core',side,('at',('r',src.s,acc),track))
                mark=1+15*c+3*track+2
                assert P.head[0]==mark and P.tapes[0].get(mark,0)==int(c==col)
                assert elapsed==3*track+4+16*c
                inspections+=1;misses+=int(c!=col)
            for _ in range(4):P.step();readrows+=1
            acc=acc+(trit,)
            p0=1+15*col+3*track
            assert P.head[0]==p0
            want=('beginread',src.s,track+1,acc) if track<4 else ('choose',src.s,acc)
            assert C.decode_core(P.s-S)==('core',side,('rew',want))
            for _ in range(p0+1):P.step();readrew+=1
            assert P.head[0]==0 and C.decode_core(P.s-S)==('core',side,want)
            assert all(P.tapes[0].get(i,0)==expected.get(i,0)for i in range(newend+1))
            assert P.head[1]==offset+src.h and tuple(P.tapes[1].get(i,0)for i in range(len(payload)))==payload
            assert P.out==[1,0,1,1,0]
            reads+=1
        # Actual choose uses virtual query symbol and physical five-trit
        # tuple. Observe real source row provenance and literal write rows.
        av=0 if src.h==0 else 3 if src.h==len(QUERY)+1 else 1+QUERY[src.h-1]
        rid=N.scan_index(src.s,av,acc)
        oldrow=C.rows[rid]
        P.step()
        z=C.decode_core(P.s-S)
        assert z[0]=='core' and z[2][0]=='beginwrite'
        assert z[2][1]==oldrow.dest and z[2][2].rid==rid and z[2][3]==0
        choices+=1
        # Continue actual packed target; every selected high and low write
        # uses original table action and changes exactly one scratch trit.
        # Compute the independent actual next source row before
        # checking each intermediate track boundary of the wrapper.
        new=N.Machine(QUERY,5,q,lambda s,a,w:C.rows[N.scan_index(s,a,w)])
        new.s=src.s;new.h=src.h;new.head=src.head[:];new.tapes=[dict(t)for t in src.tapes];new.t=src.t
        new.step()
        assert all(src.tapes[tr].get(k+1,0)==0 and src.head[tr]!=k+1 for tr in range(5));old_cols_blank+=5
        seen=[]
        def check_mixed(done):
            global mixed,physical_mixed
            assert P.tapes[0].get(0)==2 and P.tapes[0].get(newend)==2
            assert not any(v for p,v in P.tapes[0].items()if p>newend)
            for col,tr in product(range(k+2),range(5)):
                Q=new if tr<done else src
                vv=Q.tapes[tr].get(col,0)
                assert P.tapes[0].get(1+15*col+3*tr,0)==vv//2
                assert P.tapes[0].get(1+15*col+3*tr+1,0)==vv%2
                assert P.tapes[0].get(1+15*col+3*tr+2,0)==int(Q.head[tr]==col)
                physical_mixed+=3
            assert P.head[0]==0 and P.head[1]==offset+src.h
            mixed+=1
        check_mixed(0)
        for _ in range(200000):
            z=C.decode_core(P.s-S)
            if z[0]=='core' and z[2][0] in ('whigh','wlow'):
                label,ctx,tr=z[2];assert ctx[0]=='w' and ctx[2].rid==rid
                trit=oldrow.actions[tr];part=0 if label=='whigh' else 1
                p0=1+15*src.head[tr]+3*tr+part
                assert P.head[0]==p0
                beforewrite=dict(P.tapes[0]);beforequery=dict(P.tapes[1]);beforeout=P.out[:]
                P.step()
                desired=trit//2 if part==0 else trit%2
                beforewrite[p0]=desired
                assert {i:v for i,v in P.tapes[0].items()if v}=={i:v for i,v in beforewrite.items()if v}
                assert P.tapes[1]==beforequery and P.out==beforeout
                seen.append((tr,part));writes+=1
            elif z[0]=='core' and z[2][0]=='at' and z[2][1][0]=='w':
                label,ctx,tr=z[2];assert ctx[2].rid==rid
                p0=P.head[0]
                assert (p0-1)%15==3*tr+2
                col=(p0-1)//15
                assert P.tapes[0].get(p0,0)==int(col==src.head[tr])
                writeinspections+=1
                P.step()
            elif z[0]=='core' and z[2][0]=='wmark':
                label,ctx,tr=z[2];assert ctx[2].rid==rid
                m=oldrow.actions[6+tr];pos=1+15*src.head[tr]+3*tr+2
                assert P.head[0]==pos and P.tapes[0].get(pos,0)==1
                old=dict(P.tapes[0]);P.step();moves+=1
                if m!=1:
                    old[pos]=0
                    assert P.head[0]==pos+(1 if m==2 else -1)
                else: assert P.head[0]==pos-1
                assert {i:v for i,v in P.tapes[0].items()if v}=={i:v for i,v in old.items()if v}
            elif z[0]=='core' and z[2][0]=='move' and P.tapes[0].get(P.head[0],0)==2:
                _,ctx,tr,m,k2=z[2];assert ctx[2].rid==rid and m==0 and P.head[0]==0
                assert src.head[tr]==0
                P.step();clamps+=1
            elif z[0]=='core' and z[2][0]=='set':
                _,ctx,tr=z[2];m=oldrow.actions[6+tr]
                cnew=max(0,src.head[tr]+(1 if m==2 else -1))
                pos=1+15*cnew+3*tr+2
                assert m!=1 and P.head[0]==pos and P.tapes[0].get(pos,0)==0
                old=dict(P.tapes[0]);old[pos]=1
                P.step();sets+=1
                assert P.head[0]==pos-1
                assert {i:v for i,v in P.tapes[0].items()if v}=={i:v for i,v in old.items()if v}
            elif z[0]=='core' and z[2][0]=='rew' and z[2][1][0]=='after':
                old=dict(P.tapes[0]);before=P.head[0]
                P.step();writererew+=1
                assert P.head[0]==max(0,before-1)
                assert {i:v for i,v in P.tapes[0].items()if v}=={i:v for i,v in old.items()if v}
            else:P.step()
            z=C.decode_core(P.s-S)
            if z[0]=='core' and z[2][0]=='beginwrite':
                done=z[2][3]
                if done>0:check_mixed(done)
            if z[0]=='core' and z[2][0]=='finish':
                check_mixed(5)
            if z[0]=='core' and z[2][0]=='boundary':break
        else:raise AssertionError('macro')
        assert seen==[(tr,p)for tr in range(5)for p in range(2)]
        src.step()
        assert z[2][1]==src.s
        for c in range(k+2):
            for tr in range(5):
                vv=src.tapes[tr].get(c,0)
                assert P.tapes[0].get(1+15*c+3*tr,0)==vv//2
                assert P.tapes[0].get(1+15*c+3*tr+1,0)==vv%2
                assert P.tapes[0].get(1+15*c+3*tr+2,0)==int(src.head[tr]==c)
        cases+=1
print('actual right sweeps',cases,'literal phase2 rows',scans,'retained physical cells',retained,'old output bits',payloads)
print('literal append rows',appends,'literal rewind rows',rewinds,'exact grown grids',cases)
print('actual five-track reads',reads,'marker inspections',inspections,'misses',misses,'read rows',readrows,'read rewind rows',readrew)
print('actual source-row choices',choices,'exact selected scratch writes',writes)
print('mixed grid boundaries',mixed,'literal scratch bit comparisons',physical_mixed,'genuine old new-column blank controls',old_cols_blank)
print('write inspections',writeinspections,'move actions',moves,'left clamps',clamps,'set markers',sets,'write rewind rows',writererew)
