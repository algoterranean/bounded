"""D464 physical work-delta and exact mismatch-counter controls on actual native traces."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
P24=cnf([[1,-1]]);T33=cnf([[1,-1,1]])
def source(s,i,a,b):
    if s==0:return 1,a,b,2,2,1,1
    if s==1:
        if i==3:return 2,a,b,0,0,1,0
        return 1,i,b,2,2,1,0
    if i==0:return 3,a,b,1,1,1,0
    return 2,a,i%3,0,0,2,0
e=table(3,source);q,rs=read_table(e)
def trace(F):
    raw=[0]+[int(x)+1 for x in F]+[3]
    i=s=h=j=0;A={};B={};out='';R=[(i,s,h,j,A.copy(),B.copy(),out)]
    for _ in range((len(F)+2)**2):
        d,a,b,di,dh,dj,x=rs[((s*4+raw[i])*3+A.get(h,0))*3+B.get(j,0)]
        for W,p,v in ((A,h,a),(B,j,b)):
            if v:W[p]=v
            else:W.pop(p,None)
        i=min(len(raw)-1,max(0,i+di-1));h=max(0,h+dh-1);j=max(0,j+dj-1);s=d
        if x:out+=str(x-1)
        R.append((i,s,h,j,A.copy(),B.copy(),out))
        if s>=q:return R
    return R
def profile(c):
    i,s,h,j,A,B,out=c
    return s,h,j,A,B
def mismatch(A,B,p):
    return sum(W.get(k,0)!=Vv.get(k,0) for W,Vv in ((A,p[3]),(B,p[4])) for k in set(W)|set(Vv))
def patch(p,z,dictionary):
    s,h,j,A,B=p;A=A.copy();B=B.copy();heads=[h,j];tapes=[A,B]
    counters=[mismatch(A,B,x) for x in dictionary];rows=0
    assert counters[dictionary.index(p)]==0
    def motion(k,goal):
        nonlocal rows
        while heads[k]!=goal:
            heads[k]+=1 if heads[k]<goal else -1
            assert heads[k]>=0;rows+=1
    def write(k,v):
        nonlocal rows
        W=tapes[k];i=heads[k];a=W.get(i,0)
        for j2,x in enumerate(dictionary):
            c=x[3+k].get(i,0);counters[j2]+=int(v!=c)-int(a!=c)
        if v:W[i]=v
        else:W.pop(i,None)
        assert counters==[mismatch(A,B,x) for x in dictionary]
        rows+=1
    formula=0
    for k in (0,1):
        W=tapes[k];target=z[3+k];diff=sorted(i for i in set(W)|set(target) if W.get(i,0)!=target.get(i,0))
        h0=heads[k];hf=z[1+k]
        if not diff:motion(k,hf);formula+=abs(h0-hf);continue
        lo,hi=diff[0],diff[-1]
        cost1=abs(h0-lo)+hi-lo+abs(hi-hf)
        cost2=abs(h0-hi)+hi-lo+abs(lo-hf)
        formula+=min(cost1,cost2)+len(diff)
        for i in diff if cost1<=cost2 else reversed(diff):
            motion(k,i);write(k,target.get(i,0))
        motion(k,hf)
    assert rows==formula and heads==[z[1],z[2]] and A==z[3] and B==z[4]
    return rows
N=600;H=(N+2)**2
records=[]
for r in (0,1,2,4,7):
    F=cnf([[-1]])+P24*r
    b=next(b for b in range(8) if (N-len(F)-33*b)%24==0)
    G=F+T33*b+P24*((N-len(F)-33*b)//24)
    assert len(G)==N
    R=trace(G);assert V(G,R[-1][-1]) and R[-1][1]==q
    n=len(F);entry=next(i for i,c in enumerate(R) if c[0]==n+1)
    exit=next(i for i in range(entry+1,len(R)) if R[i][0]==n)
    records.append((F,R,entry,exit))
D=[profile(R[a]) for F,R,a,b in records]
def affine_diff(p,z):
    # Encode just changed one-hot bits; common blank trits cancel.
    x=set()
    for off,a,b in ((0,p[0],z[0]),(q,p[1],z[1]),(q+H+1,p[2],z[2])):
        if a!=b:x.update((off+a,off+b))
    off=q+2*(H+1)
    for k in (0,1):
        for i in set(p[3+k])|set(z[3+k]):
            a,b=p[3+k].get(i,0),z[3+k].get(i,0)
            if a!=b:x.update((off+3*i+a,off+3*i+b))
        off+=3*(H+1)
    return x
basis={};traffic=adequate=basechecks=0
for j,(F,R,a,b) in enumerate(records):
    p,z=profile(R[a]),profile(R[b]);delta=patch(p,z,D)
    counters=[mismatch({}, {}, x) for x in D]
    for old,new in zip(R[:a],R[1:a+1]):
        for k in (0,1):
            coord=old[2+k];oldv=old[4+k].get(coord,0);newv=new[4+k].get(coord,0)
            for j2,x in enumerate(D):
                c=x[3+k].get(coord,0);counters[j2]+=int(newv!=c)-int(oldv!=c)
        assert counters==[mismatch(new[4],new[5],x) for x in D];basechecks+=1
    assert counters[j]==0
    n=len(F);base=a+len(R)-1-b
    charge=2*n+5+base+delta+len(R[b][-1])-len(R[a][-1])+3
    if charge>(n+2)**2:traffic+=1
    else:adequate+=1
    if j:
        x=affine_diff(p,D[0])
        while x:
            k=max(x)
            if k not in basis:basis[k]=x;break
            x=x^basis[k]
print('actual successful high-work entries',len(records),'delta/traffic escapes',traffic,'adequate scripts',adequate,'affine entry dimension',len(basis),'base mismatch checks',basechecks)
assert traffic and adequate and len(basis)>=3
