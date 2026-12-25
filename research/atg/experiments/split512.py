"""D512 actual serialized source control: split normalization and physical seam macros."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
P=cnf([[1,-1]]);T=cnf([[1,-1,1]])
L=R=300;nbase=L+R;N=900
def pad(n):
    b=next(b for b in range(8) if (n-33*b)%24==0 and n>=33*b)
    return T*b+P*((n-33*b)//24)
# Recurrent right-moving R,R,L and return L,L,R, true wall acceptance.
q=7
def source(s,i,a,b):
    if s==0:return 1,a,b,2,1,1,0
    if i==3:return 4,a,b,0,1,1,0
    if i==0:
        if s>=4:return q,a,b,1,1,1,1
        return 1,a,b,2,1,1,0
    if s in (1,2,3):return 1+(s%3),a,b,0 if s==3 else 2,1,1,0
    return 4+(s-3)%3,a,b,2 if s==6 else 0,1,1,0
e=table(q,source);q,rs=read_table(e)
def row(s,scan):
    d,a,b,di,dj,dk,x=rs[((s*4+scan)*3)*3]
    assert a==b==0 and dj==dk==1
    return d,di-1,x
def actual(G):
    raw=[0]+[int(x)+1 for x in G]+[3];i=s=0;rows=[];out=''
    for _ in range((len(G)+2)**2):
        scan=raw[i];d,di,x=row(s,scan);j=min(len(raw)-1,max(0,i+di))
        rows.append((i,j,s,d,x));i,s=j,d
        if x:out+=str(x-1)
        if s>=q:return rows,out
    return rows,out
def projected(F,split,A,B,tail):
    G=F[:split]+A+F[split:]+B+tail
    assert len(G)==N
    n=len(F);real={0:0}
    for p in range(1,n+1):real[p if p<=split else L+p-split]=p
    # map whole known logical intervals; combine adjacent pads at empty right side
    if split==n:blocks=[(split+1,nbase,split,A+B)]
    else:blocks=[(split+1,L,split,A),(L+n-split+1,nbase,n,B)]
    blocks.append((nbase+1,N+1,n,tail))
    s=i=physical=0;Rrows=[];out='';events=0;anchor_moves=0
    while s<q:
        events+=1
        if i in real:
            assert physical==real[i]
            scan=0 if i==0 else int(F[physical-1])+1
            d,di,x=row(s,scan);j=max(0,i+di)
            Rrows.append((i,j,s,d,x));i,s=j,d
            if x:out+=str(x-1)
            if i in real:
                new=real[i];assert abs(new-physical)<=1;physical=new
            elif i==nbase+1:
                assert abs(n+1-physical)<=1;physical=n+1
            # otherwise hold actual departing real cell
        else:
            lo,hi,seam,w=next(z for z in blocks if z[0]<=i<=z[1])
            assert physical in (seam,seam+1)
            if lo==nbase+1:assert physical==n+1
            while lo<=i<=hi and s<q:
                scan=3 if i==N+1 else int(w[i-lo])+1
                d,di,x=row(s,scan);j=min(N+1,i+di)
                Rrows.append((i,j,s,d,x));i,s=j,d
                if x:out+=str(x-1)
            if s>=q:break
            new=real[i] if i in real else n+1
            assert abs(new-physical)<=1;anchor_moves+=new!=physical;physical=new
    assert events<=q*(n+6)
    return Rrows,out,events,anchor_moves
checks=events=moves=0
for F in (cnf([[-1]]),cnf([[-1]])+P,cnf([[-1]])+P*2,P+cnf([[-1]]),P+P+cnf([[-1]])):
    # first complete clause known in these explicit finite cases
    split=len(cnf([[-1]])) if F.startswith(cnf([[-1]])) else len(P)
    A=pad(L-split);B=pad(R-(len(F)-split))
    for tag in (P,cnf([[-1,1]])):
        tail=tag+pad(N-nbase-len(tag));G=F[:split]+A+F[split:]+B+tail
        old=actual(G);new=projected(F,split,A,B,tail)
        assert old==new[:2] and V(F,new[1]) and V(G,new[1])
        assert len(G)==N and len(F[:split]+A)==L
        checks+=len(old[0]);events+=new[2];moves+=new[3]
print('normalized same-cut trials',10,'actual reconstructed rows',checks,'compressed events',events,'seam exit moves',moves)
