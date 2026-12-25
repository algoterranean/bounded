"""D784: actual native two-counter far-marker terminal fixture and exact support-maximum controls.

Uses literal binary R initialization (NOT the arbitrary dynamic WTS classifier),
then genuine finite-state data-driven countdown/cleanup. Explicit L22 monotone
pairing instances are tested; no unique old numeric tag assignment is presumed.
"""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf

def marker_table(R):
    bits=list(map(int,bin(R)[:1:-1]))  # LSB first, literal fixture initialization only
    w=len(bits);assert R>w+2
    names=['start']+[f'init{j}' for j in range(w)]+['init_turn','init_rewind']
    for driver in 'ab':
        names += [driver+'_'+s for s in ('start','scan0','scan1','rewind0','rewind1',
                  'dstart','borrow','drewind','mark1','mark2',
                  'erase_start','erase_seek','erase')]
    names += ['b_skip1','b_skip2','b_skip3','b_seek_counter','b_counter_rewind',
              'b_far_start','b_far_seek','b_far_second','input_right']
    ids={name:j for j,name in enumerate(names)};q=len(names)
    assert len(ids)==len(names)
    def transition(s,i,a,b):
        name=names[s]
        def act(dest,wa=a,wb=b,di=1,da=1,db=1):
            return (q+1 if dest=='NO' else ids[dest],wa,wb,di,da,db,0)
        def drive(driver,dest,write=None,move=1,target=1):
            if driver=='a':return act(dest,wa=a if write is None else write,da=move,db=target)
            return act(dest,wb=b if write is None else write,db=move,da=target)
        if name=='start':
            if a==b==0:return act('init0',da=2,db=2)
        elif name.startswith('init') and name[4:].isdigit():
            j=int(name[4:]);v=bits[j]+1
            if a==b==0:return act('init'+str(j+1) if j+1<w else 'init_turn',wa=v,wb=v,da=2,db=2)
        elif name=='init_turn':
            if a==b==0:return act('init_rewind',da=0,db=0)
        elif name=='init_rewind':
            if a==b==0:return act('a_start')
            if a in (1,2) and b in (1,2):return act(name,da=0,db=0)
        elif len(name)>2 and name[0] in 'ab' and name[1]=='_':
            driver=name[0];phase=name[2:];v=a if driver=='a' else b
            target=b if driver=='a' else a;pref=driver+'_'
            if phase=='start' and v==0:return drive(driver,pref+'scan0',move=2)
            if phase in ('scan0','scan1'):
                flag=int(phase[-1])
                if v==0:return drive(driver,pref+'rewind'+str(flag),move=0)
                return drive(driver,pref+'scan'+str(int(flag or v==2)),move=2)
            if phase in ('rewind0','rewind1'):
                if v!=0:return drive(driver,name,move=0)
                return drive(driver,pref+('dstart' if phase[-1]=='1' else 'mark1'))
            if phase=='dstart' and v==0:return drive(driver,pref+'borrow',move=2)
            if phase=='borrow':
                if v==1:return drive(driver,name,write=2,move=2)
                if v==2:return drive(driver,pref+'drewind',write=1,move=0)
            if phase=='drewind':
                if v!=0:return drive(driver,name,move=0)
                return drive(driver,pref+'start',target=2)
            if phase=='mark1' and v in (0,1,2):
                if target==0:
                    return act(pref+'mark2',wb=1,db=2) if driver=='a' else act(pref+'mark2',wa=1,da=2)
            if phase=='mark2' and target==0:
                return act('b_skip1',wb=2,db=2) if driver=='a' else act('b_erase_start',wa=2,da=2)
            if phase=='erase_start' and v==0:return drive(driver,pref+'erase_seek',move=2)
            if phase=='erase_seek':
                if v!=0:return drive(driver,name,move=2)
                return drive(driver,pref+'erase',move=0)
            if phase=='erase':
                if v!=0:return drive(driver,name,write=0,move=0)
                return act('b_start' if driver=='a' else 'b_far_start')
        # the physical bridge states also start with b_, but are not macro phases above
        if name=='b_skip1' and b==0:return act('b_skip2',db=0)
        if name=='b_skip2' and b==2:return act('b_skip3',db=0)
        if name=='b_skip3' and b==1:return act('b_seek_counter',db=0)
        if name=='b_seek_counter':
            return act(name if b==0 else 'b_counter_rewind',db=0)
        if name=='b_counter_rewind':
            return act('a_erase_start') if b==0 else act(name,db=0)
        if name=='b_far_start' and b==0:return act('b_far_seek',db=2)
        if name=='b_far_seek':
            if b==0:return act(name,db=2)
            if b==1:return act('b_far_second',db=2)
        if name=='b_far_second' and b==2:return act('input_right',db=2)
        if name=='input_right':
            return act('NO') if i==3 else act(name,di=2)
        return act('NO')
    return table(q,transition),w

def actual_trace(e,F):
    q,rules=read_table(e)
    tape=[0]+[int(v)+1 for v in F]+[3]
    A={};B={};s=i=j=k=0;out=''
    def snap():return (s,i,j,k,tuple(sorted(A.items())),tuple(sorted(B.items())),out)
    rows=[snap()]
    while s<q:
        idx=((s*4+tape[i])*3+A.get(j,0))*3+B.get(k,0)
        dst,wa,wb,di,dj,dk,x=rules[idx]
        if wa:A[j]=wa
        else:A.pop(j,None)
        if wb:B[k]=wb
        else:B.pop(k,None)
        i=min(len(tape)-1,max(0,i+di-1));j=max(0,j+dj-1);k=max(0,k+dk-1);s=dst
        if x:out+=str(x-1)
        rows.append(snap())
        assert len(rows)<500000
    return q,rows

def P(x,y):return (x+y)**2+x

def fold(xs,right=True):
    if len(xs)==1:return xs[0]
    if right:return P(xs[0],fold(xs[1:],right))
    return P(fold(xs[:-1],right),xs[-1])

def addr(tag,coords,right=True):
    return P(tag,fold(tuple(coords),right))

def static_addrs(q,right):
    b=(q+1).bit_length()
    bits=[addr(0,(b,),right)]
    bits += [addr(1,(r,i),right) for r in range(q+2) for i in range(b) if (r>>i)&1]
    return bits

def rowmax(row,t,B,right,perm,split):
    s,i,j,k,A,Bt,out=row
    assert not out
    tags=[addr(2,(t,s),right),addr(3,(t,i),right),addr(4,(t,j),right),addr(5,(t,k),right),addr(8,(t,0),right)]
    for tape,stored in enumerate((A,Bt)):
        # Each one-hot symbol plane's maximum coordinate at this row.
        # B is an actually included blank cell; all finite test heads stay far below.
        assert all(c<B for c,v in stored)
        maxc={0:B}
        for c,v in stored:maxc[v]=max(c,maxc.get(v,-1))
        for v,c in maxc.items():
            if split:tags.append(addr(10+3*tape+v,(t,c),right))
            else:
                data=(t,c,v);tags.append(addr(6+tape,tuple(data[p] for p in perm),right))
    return max(tags)

def exhaustive_rowmax(row,t,B,right,perm):
    tags=[addr(2,(t,row[0]),right),addr(3,(t,row[1]),right),
          addr(4,(t,row[2]),right),addr(5,(t,row[3]),right),addr(8,(t,0),right)]
    for tape,stored in enumerate((row[4],row[5])):
        a=dict(stored)
        for c in range(B+1):
            data=(t,c,a.get(c,0));tags.append(addr(6+tape,tuple(data[p] for p in perm),right))
    return max(tags)

cases=0;rows_count=0;layout_checks=0;literal_cell_checks=0
for R in (8,9,14,15,16,17,23,31,32,33,47,63,64,65,95,127):
    for F in ('',cnf([[1]])):
        E,w=marker_table(R);q,rows=actual_trace(E,F);tau=len(rows)-1
        expected=(q+1,len(F)+1,R+2,R+2,((R,1),(R+1,2)),((R,1),(R+1,2)),'')
        assert rows[-1]==expected,(R,F,rows[-1])
        assert tau<=100*R*(w+1)+100*(len(F)+w+1)
        for row in rows:
            assert row[1]<=len(F)+1 and max(row[2],row[3])<=R+2
            assert row[0]<=q+1 and not row[-1]
            for tape in (row[4],row[5]):
                assert all((v in (1,2) and c<=R+(v-1)) for c,v in tape)
        B=2*tau+7;assert B>R+2
        for right in (True,False):
            for perm in itertools.permutations((0,1,2)):
                for split in (False,True):
                    static=max(static_addrs(q,right))
                    pred=max(static,rowmax(expected,B,B,right,perm,split))
                    # include all actual rows; later ones exact freeze and monotone in time
                    actual=max(static,max(rowmax(row,t,B,right,perm,split) for t,row in enumerate(rows)),
                               rowmax(rows[-1],B,B,right,perm,split))
                    assert actual==pred
                    if not split and R in (8,15,32):
                        for t in (0,tau//2,tau,B):
                            row=rows[min(t,tau)]
                            assert rowmax(row,t,B,right,perm,split)==exhaustive_rowmax(row,t,B,right,perm)
                            literal_cell_checks+=1
                    layout_checks+=1
        cases+=1;rows_count+=len(rows)
print(f'PASS far-marker native tapes: {cases} genuine tables/runs, {rows_count} actual rows, {layout_checks} paired-layout maxima, {literal_cell_checks} exhaustive cell-row comparisons')
