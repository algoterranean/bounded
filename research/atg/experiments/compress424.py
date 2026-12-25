"""D424 annotated deletion and virtual padding controls (not a serialized menu wrapper)."""
from pathlib import Path
from collections import defaultdict
from random import Random
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,V,cnf

P24=cnf([[1,-1]]);T33=cnf([[1,-1,1]])
assert len(P24)==24 and len(T33)==33

def actual(e,F,limit):
    q,rs=read_table(e);raw=[0]+[int(x)+1 for x in F]+[3]
    i=s=a=b=0;out='';rows=[];cuts=defaultdict(list)
    for _ in range(limit):
        scan=raw[i];d,aa,bb,di,dj,dk,x=rs[((s*4+scan)*3+a)*3+b]
        assert dj==dk==1
        i2=min(len(raw)-1,max(0,i+di-1))
        if x:out+=str(x-1)
        rows.append((i,i2,d,aa,bb,out,scan))
        if i2!=i:cuts[min(i,i2)].append((i2-i,d,aa,bb,len(out)))
        i,s,a,b=i2,d,aa,bb
        if s>=q:return s==q,out,rows,cuts
    return False,out,rows,cuts

def virtual(e,F,pad,limit):
    q,rs=read_table(e);raw=[0]+[int(x)+1 for x in F]+[3];tail=[int(x)+1 for x in pad]+[3]
    i=s=a=b=0;o=None;out='';rows=[]
    for _ in range(limit):
        before=i if o is None else len(F)+1+o
        scan=raw[i] if o is None else tail[o]
        d,aa,bb,di,dj,dk,x=rs[((s*4+scan)*3+a)*3+b]
        assert dj==dk==1
        if o is not None:
            if o==0 and di==0:i=len(F);o=None
            else:o=min(len(pad),max(0,o+di-1))
        else:
            i=min(len(raw)-1,max(0,i+di-1))
            if i==len(raw)-1 and pad:o=0
        after=i if o is None else len(F)+1+o
        if x:out+=str(x-1)
        rows.append((before,after,d,aa,bb,out,scan))
        s,a,b=d,aa,bb
        if s>=q:return s==q,out,rows
    return False,out,rows

# initial zero append, zigzag interior, final one append on true right sentinel
def solver(s,i,a,b):
    if s==0:return 1,a,b,2,1,1,1
    if i==3:return 4,a,b,1,1,1,2
    if i==0:return 1,a,b,2,1,1,0
    return (2 if s==1 else 3 if s==2 else 1),a,b,(0 if s==3 else 2),1,1,0
e=table(4,solver);F=cnf([[-1],[2]])
deletions=0
for b,R in product(range(8),range(10,30,3)):
    base=F+T33*b;G=base+P24*R
    for _ in range(4):
        ok,out,rows,cuts=actual(e,G,(len(G)+2)**2)
        assert ok and out=='01' and V(G,out)
        assert rows[-1][6]==3
        sig={}
        for j in range(1,(len(G)-len(base))//24):
            i=len(base)+24*j;k=tuple(cuts[i])
            if k in sig:
                H=G[:sig[k]]+G[i:]
                ok2,out2,r2,_=actual(e,H,(len(H)+2)**2)
                assert ok2 and out2==out and V(H,out2) and r2[-1][0]==len(H)+1
                G=H;deletions+=1;break
            sig[k]=i
        else:break
rng=Random(424);tables=[e]
for _ in range(8):
    q=3;rows={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),rng.randrange(3),1,1,rng.randrange(3)) for s,i,a,b in product(range(q),range(4),range(3),range(3))}
    tables.append(table(q,lambda s,i,a,b:rows[s,i,a,b]))
Fs=[F,cnf([[1,-1]]),cnf([[2],[-2,2]]),'0','']
trials=menu=0
for e,F in product(tables,Fs):
    P=read_table(e)[0]*9
    expected=False
    for b,r in product(range(8),range(3)):
        pad=T33*b+P24*r
        limit=P*(len(F)+len(pad)+2)
        old=actual(e,F+pad,limit)
        v=virtual(e,F,pad,limit)
        assert old[:3]==v
        if old[0] and V(F,old[1]):expected=True
        trials+=1
    found=any((lambda z:z[0] and V(F,z[1]))(virtual(e,F,T33*b+P24*r,P*(len(F)+231+2*24+2))) for b,r in product(range(8),range(3)))
    assert found==expected
    menu+=1
print('annotated-deletion successes',deletions,'exact virtual suffix trials',trials,'short-menu comparisons',menu)
