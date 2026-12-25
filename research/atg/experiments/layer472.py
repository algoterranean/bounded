"""D472 exact time-layer stationary/tail event controls on serialized native tables."""
from pathlib import Path
from collections import defaultdict
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
P24=cnf([[1,-1]]);T33=cnf([[1,-1,1]])
def make(delay,reverse):
    q=2*delay
    def row(s,i,a,b):
        direction=s//delay;phase=s%delay
        if i==3 and direction==0:
            if reverse:return delay,a,b,0,1,1,0
            return q,a,b,1,1,1,1
        if i==0 and direction==1:return q,a,b,1,1,1,1
        # every row changes a fresh real work cell; actual input stays for most rows
        return direction*delay+(phase+1)%delay,1,2,(2 if direction==0 else 0) if phase==delay-1 else 1,2,2,0
    return table(q,row)
def step(e,q,rs,c,scan,n):
    i,s,h,j,A,B,out=c
    d,a,b,di,dh,dj,x=rs[((s*4+scan)*3+A.get(h,0))*3+B.get(j,0)]
    A=A.copy();B=B.copy()
    if a:A[h]=a
    else:A.pop(h,None)
    if b:B[j]=b
    else:B.pop(j,None)
    i=min(n+1,max(0,i+di-1));h=max(0,h+dh-1);j=max(0,j+dj-1)
    if x:out+=str(x-1)
    return i,d,h,j,A,B,out
def actual(e,F):
    q,rs=read_table(e);raw=[0]+[int(x)+1 for x in F]+[3];n=len(F)
    R=[(0,0,0,0,{},{},'')]
    for _ in range((n+2)**2):
        c=R[-1];R.append(step(e,q,rs,c,raw[c[0]],n))
        if R[-1][1]>=q:break
    return R
def content(c):return tuple(sorted(c[4].items())),tuple(sorted(c[5].items()))
def events(e,R,n):
    q,_=read_table(e);t=0;out=[]
    while t<len(R)-1 and R[t][1]<q:
        out.append(t);base=R[t][0]<=n;j=t+1
        while j<len(R)-1 and R[j][1]<q:
            if base and R[j][0]!=R[t][0] or not base and R[j][0]<=n:break
            j+=1
        t=j
    return out
def replay(e,F,tail,charts,limit):
    q,rs=read_table(e);n=len(F);full=n+len(tail)
    raw=[0]+[int(x)+1 for x in F];suffix=[int(x)+1 for x in tail]+[3]
    c=(0,0,0,0,{},{},'');R=[c];capture='';count=0;ev=0
    while len(R)-1<limit and c[1]<q:
        t=len(R)-1
        if content(c) not in charts.get(t,set()):return R,ev,t,capture
        ev+=1;base=c[0]<=n;start=c[0]
        symbol=raw[start] if base else None
        old=c
        while len(R)-1<limit:
            scan=symbol if base else suffix[c[0]-n-1]
            c=step(e,q,rs,c,scan,full);R.append(c)
            if c[1]>=q or base and c[0]!=start or not base and c[0]<=n:break
        emitted=c[-1][len(old[-1]):]
        capture+=emitted[:max(0,n-count)];count+=len(emitted)
        assert count==len(c[-1])
    assert capture==c[-1][:n]
    return R,ev,None,capture
N=120
records=[];comparisons=total_events=0
for e in (make(7,False),make(5,True)):
    atlas=defaultdict(set);examples=[]
    for F in (cnf([[-1]]),cnf([[1,-1]]),cnf([[-1]])+P24):
        b=next(b for b in range(8) if (N-len(F)-33*b)%24==0 and N-len(F)>=33*b)
        tail=T33*b+P24*((N-len(F)-33*b)//24);G=F+tail
        R=actual(e,G);assert V(G,R[-1][-1]) and R[-1][1]>=read_table(e)[0]
        E=events(e,R,len(F));examples.append((F,tail,R,E))
        for t in E:atlas[t].add(content(R[t]))
    assert max(map(len,atlas.values()))==1
    all_points=set().union(*atlas.values());assert len(all_points)>10
    for F,tail,R,E in examples:
        R2,k,escape,cap=replay(e,F,tail,atlas,(N+2)**2)
        assert escape is None and R2==R and k==len(E) and V(F,cap)
        assert k<=3*(len(F)+2);comparisons+=len(R);total_events+=k
        t=E[len(E)//2];bad={j:set(v) for j,v in atlas.items()};bad[t]=set()
        Q,e_count,esc,_=replay(e,F,tail,bad,(N+2)**2)
        assert esc==t and Q==R[:t+1]
    records.append((len(all_points),len(atlas),max(map(len,atlas.values()))))
print('exact rows',comparisons,'compressed events',total_events,'time-layer singleton atlas records',records)
