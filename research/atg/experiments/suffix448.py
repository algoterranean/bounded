"""D448 exact silent-tail summary/expanded actual-clock controls."""
from pathlib import Path
from itertools import product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V,run

P24=cnf([[1,-1]]);T33=cnf([[1,-1,1]])
def actual(e,F,limit):
    q,rs=read_table(e);tape=[0]+[int(x)+1 for x in F]+[3]
    i=s=a=b=0;rows=[];out=''
    for _ in range(limit):
        scan=tape[i];d,aa,bb,di,dj,dk,x=rs[((s*4+scan)*3+a)*3+b]
        assert dj==dk==1
        j=min(len(tape)-1,max(0,i+di-1))
        rows.append((i,j,d,aa,bb,x,scan))
        if x:out+=str(x-1)
        i,s,a,b=j,d,aa,bb
        if s>=q:return s==q,out,rows
    return False,out,rows
def summary(e,tail,p,U):
    q,rs=read_table(e);tape=[int(x)+1 for x in tail]+[3]
    i=0;s,a,b=p;assert s in U
    seen={};rows=[]
    while True:
        cfg=(i,s,a,b)
        if cfg in seen:return 'loop',rows,seen[cfg]
        seen[cfg]=len(rows)
        scan=tape[i];d,aa,bb,di,dj,dk,x=rs[((s*4+scan)*3+a)*3+b]
        assert dj==dk==1 and x==0
        j=min(len(tape)-1,i+di-1)
        rows.append((i,j,d,aa,bb,x,scan))
        i,s,a,b=j,d,aa,bb
        if s>=q:return 'accept' if s==q else 'reject',rows,None
        assert s in U
        if i<0:return 'return',rows,None
def compressed(e,base,tail,limit,U,stats):
    q,rs=read_table(e);raw=[0]+[int(x)+1 for x in base]
    i=s=a=b=0;rows=[];out='';seen={};events=0
    while len(rows)<limit:
        cfg=(i,s,a,b)
        if cfg in seen:
            old=seen[cfg];period=rows[old:]
            assert period
            repeat=(period*((limit-len(rows)+len(period)-1)//len(period)))[:limit-len(rows)]
            rows+=repeat;out+=''.join(str(z[5]-1) for z in repeat if z[5])
            stats['event_loop']+=1
            return False,out,rows,events
        seen[cfg]=len(rows);events+=1
        if i==len(raw):
            kind,S,c=summary(e,tail,(s,a,b),U)
            stats[kind]+=1
            # All static path rows have actual relative input coordinates.
            old=[(x+i,y+i,*z) for x,y,*z in S]
            if kind=='loop':
                pre=old[:c];period=old[c:]
                need=limit-len(rows)
                rr=(pre+period*((need+len(period)-1)//len(period)))[:need]
                rows+=rr;return False,out,rows,events
            if len(rows)+len(old)>limit:
                rows+=old[:limit-len(rows)]
                stats['macro_truncated']+=1
                return False,out,rows,events
            rows+=old;_,i,s,a,b,_,_=old[-1]
            if kind in ('accept','reject'):return kind=='accept',out,rows,events
            if len(rows)==limit:return False,out,rows,events
            assert kind=='return' and i==len(raw)-1
        else:
            scan=raw[i];d,aa,bb,di,dj,dk,x=rs[((s*4+scan)*3+a)*3+b]
            assert dj==dk==1
            j=max(0,i+di-1)
            rows.append((i,j,d,aa,bb,x,scan))
            if x:out+=str(x-1)
            i,s,a,b=j,d,aa,bb
            if s>=q:return s==q,out,rows,events
    return False,out,rows,events

def make(mode):
    q=4
    def row(s,i,a,b):
        if s==0:return 1,a,b,2,1,1,2 # one bit before the marker
        if s==1:
            return (2 if i==2 else 1),a,b,2,1,1,0
        if mode in ('accept','reject'):return (q+int(mode=='reject') if i==3 else 2),a,b,1 if i==3 else 2,1,1,0
        if s==2:return (3 if i==3 else 2),a,b,0 if i==3 else 2,1,1,0
        if mode=='return':return (q if i==0 else 3),a,b,1 if i==0 else 0,1,1,0
        return 2,a,b,2,1,1,0 # right wall bounce
    return table(q,row),{2,3}
rng=Random(448);tables=[make(z) for z in ('accept','reject','return','loop')]
for _ in range(12):
    q=4
    rr={(s,i,a,b):(rng.choice((2,3,4,5)),rng.randrange(3),rng.randrange(3),rng.randrange(3),1,1,0) for s,i,a,b in product((2,3),range(4),range(3),range(3))}
    def row(s,i,a,b):
        if s==0:return 1,a,b,2,1,1,2
        if s==1:return (2 if i==2 else 1),a,b,2,1,1,0
        return rr[s,i,a,b]
    tables.append((table(q,row),{2,3}))
stats={k:0 for k in ('return','accept','reject','loop','macro_truncated','event_loop')}
trials=rows=0
for (e,U),F,b,r in product(tables,(cnf([[1]]),cnf([[-1]])),range(3),range(3)):
    base=F+P24+P24 # immutable tag, marker
    tail=T33*b+P24*r;G=base+tail;Q=(len(G)+2)**2
    for limit in (len(base)+3,Q): # short explicit clock control and actual native clock
        old=actual(e,G,limit)
        z=compressed(e,base,tail,limit,U,stats)
        assert old==z[:3]
        if old[0]:assert z[3]<=read_table(e)[0]*9*(len(base)+2)
        if limit==Q:assert run(e,G)==(z[0],z[1],len(z[2]))
        trials+=1;rows+=len(old[2])
print('exact clock/trace comparisons',trials,'actual expanded rows',rows,'macro cases',stats)
assert stats['return'] and stats['reject'] and stats['loop'] and stats['macro_truncated']
