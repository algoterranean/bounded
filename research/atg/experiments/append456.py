"""D456 append-aware macro replay: exact source rows and bounded physical capture."""
from pathlib import Path
from itertools import product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V,run
P24=cnf([[1,-1]]);T33=cnf([[1,-1,1]])

def actual(e,F,limit):
    q,rs=read_table(e);raw=[0]+[int(x)+1 for x in F]+[3]
    i=s=a=b=0;rows=[];out=''
    for _ in range(limit):
        scan=raw[i];d,aa,bb,di,dj,dk,x=rs[((s*4+scan)*3+a)*3+b]
        assert dj==dk==1
        j=min(len(raw)-1,max(0,i+di-1))
        rows.append((i,j,d,aa,bb,x,scan))
        if x:out+=str(x-1)
        i,s,a,b=j,d,aa,bb
        if s>=q:return s==q,out,rows
    return False,out,rows

def suffix(e,tail,p):
    q,rs=read_table(e);raw=[int(x)+1 for x in tail]+[3]
    i=0;s,a,b=p;seen={};rows=[];prefix=[0];out=''
    while True:
        cfg=(i,s,a,b)
        if cfg in seen:return 'loop',rows,seen[cfg],out,prefix
        seen[cfg]=len(rows)
        scan=raw[i];d,aa,bb,di,dj,dk,x=rs[((s*4+scan)*3+a)*3+b]
        assert dj==dk==1
        j=min(len(raw)-1,i+di-1)
        rows.append((i,j,d,aa,bb,x,scan))
        if x:out+=str(x-1)
        prefix.append(len(out));i,s,a,b=j,d,aa,bb
        if s>=q:return ('accept' if s==q else 'reject'),rows,None,out,prefix
        if i<0:return 'return',rows,None,out,prefix

def replay(e,F,tail,limit,stats):
    q,rs=read_table(e);raw=[0]+[int(x)+1 for x in F]
    i=s=a=b=0;rows=[];out='';capture='';count=0;seen={};events=0
    def add(seq,copy):
        nonlocal out,capture,count
        w=''.join(str(z[5]-1) for z in seq if z[5])
        if copy and count<len(F):capture+=w[:len(F)-count]
        out+=w;count+=len(w);rows.extend(seq)
        assert count==len(out) and len(capture)<=len(F) and out.startswith(capture)
    while len(rows)<limit:
        cfg=(i,s,a,b)
        if cfg in seen:
            cyc=rows[seen[cfg]:];assert cyc
            need=limit-len(rows);add((cyc*((need+len(cyc)-1)//len(cyc)))[:need],False)
            stats['event_loop']+=1
            return False,out,rows,capture,count,events
        seen[cfg]=len(rows);events+=1
        if i==len(raw):
            kind,S,c,outstatic,prefix=suffix(e,tail,(s,a,b))
            assert prefix[-1]==len(outstatic)
            stats[kind]+=1
            old=[(x+i,y+i,*z) for x,y,*z in S]
            need=limit-len(rows)
            if kind=='loop':
                pre=old[:c];cyc=old[c:];assert cyc
                add((pre+cyc*((need+len(cyc)-1)//len(cyc)))[:need],False)
                return False,out,rows,capture,count,events
            if len(old)>need:
                before=count;add(old[:need],False)
                assert count-before==prefix[need]
                stats['truncated']+=1
                return False,out,rows,capture,count,events
            before=count;add(old,True);assert count-before==prefix[-1]
            _,i,s,a,b,_,_=old[-1]
            if kind in ('accept','reject'):
                assert capture==out[:len(F)]
                return kind=='accept',out,rows,capture,count,events
            assert kind=='return' and i==len(raw)-1
        else:
            scan=raw[i];d,aa,bb,di,dj,dk,x=rs[((s*4+scan)*3+a)*3+b]
            assert dj==dk==1
            j=max(0,i+di-1)
            add([(i,j,d,aa,bb,x,scan)],True)
            i,s,a,b=j,d,aa,bb
            if s>=q:
                assert capture==out[:len(F)]
                return s==q,out,rows,capture,count,events
    return False,out,rows,capture,count,events

def right_emit(s,i,a,b):
    if i==3:return 1,a,b,1,1,1,2
    return 0,a,b,2,1,1,0
def overflow(s,i,a,b):
    if i==3:return 1,a,b,1,1,1,1
    return 0,a,b,2,1,1,2
def make(mode):
    q=2
    def row(s,i,a,b):
        if s==0:
            if i==3:
                if mode=='reject':return 3,a,b,1,1,1,1
                return 1,a,b,0,1,1,1
            return 0,a,b,2,1,1,2
        if mode=='return':
            if i==0:return 2,a,b,1,1,1,0
            return 1,a,b,0,1,1,1
        return 0,a,b,2,1,1,2
    return table(q,row)
tables=[table(1,right_emit),table(1,overflow),table(1,lambda s,i,a,b:(0,a,b,1,1,1,2))]+[make(m) for m in ('return','reject','loop')]
rng=Random(456)
for _ in range(12):
    q=3
    rs={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),rng.randrange(3),1,1,rng.randrange(3)) for s,i,a,b in product(range(q),range(4),range(3),range(3))}
    tables.append(table(q,lambda s,i,a,b:rs[s,i,a,b]))
stats={k:0 for k in ('return','accept','reject','loop','truncated','event_loop')}
trials=rows=overflowed=valid=0
for e,F,b,r in product(tables,(cnf([[1]]),cnf([[-1]])),range(3),range(3)):
    tail=P24+T33*b+P24*r;G=F+tail;Q=(len(G)+2)**2
    for limit in (len(F)+4,Q):
        old=actual(e,G,limit);z=replay(e,F,tail,limit,stats)
        assert old==z[:3] and z[4]==len(old[1])
        assert len(z[3])<=len(F)
        if old[0] and V(G,old[1]):
            assert z[3]==old[1] and V(F,z[3]);valid+=1
        if limit==Q:
            assert run(e,G)==(z[0],z[1],len(z[2]))
            overflowed+=len(old[1])>len(F)
        trials+=1;rows+=len(old[2])
print('exact source trace comparisons',trials,'expanded rows',rows,'overflowed native runs',overflowed,'genuine valid macro outputs',valid,'macro cases',stats)
assert overflowed and valid and stats['return'] and stats['accept'] and stats['reject'] and stats['loop'] and stats['truncated'] and stats['event_loop']
