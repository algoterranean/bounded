"""D480 finite controls: actual successful histories, aggregate-event learner.
Selects concrete missed model inputs adversarially in a finite test, NOT actual D."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
P=cnf([[1,-1]]);T=cnf([[1,-1,1]])
N=300
def target(F,i=0):
    tag=P if i==0 else cnf([[-1,1]])
    b=next(b for b in range(8) if (N-len(F)-len(tag)-33*b)%24==0)
    return F+tag+T*b+P*((N-len(F)-len(tag)-33*b)//24)
def history(e,F,i):
    G=target(F,i);q,rs=read_table(e);tape=[0]+[int(x)+1 for x in G]+[3]
    pos=s=j=k=0;A={};B={};out='';R=[]
    for t in range(1,(len(G)+2)**2+1):
        scan=tape[pos];d,a,b,di,dj,dk,x=rs[((s*4+scan)*3+A.get(j,0))*3+B.get(k,0)]
        A[j]=a;B[k]=b
        p2=min(len(tape)-1,max(0,pos+di-1));j=max(0,j+dj-1);k=max(0,k+dk-1)
        R.append((pos,p2,s,d,scan,x))
        if x:out+=str(x-1)
        pos=p2;s=d
        if s>=q:break
    assert s==q and V(G,out)
    n=len(F);t=0;events=[]
    while t<len(R):
        base=R[t][0]<=n;lab=R[t][4] if base else (n,i);z=t
        while z<len(R):
            old,new,_,d,_,_=R[z];z+=1
            if d>=q or (base and old!=new) or (not base and new<=n):break
        d=R[z-1][3]
        act='accept' if d==q else 'reject' if d>=q else ('R' if R[z-1][1]>R[z-1][0] else 'L') if base else 'return'
        bits=''.join(str(x-1) for *_,x in R[t:z] if x)
        events.append((lab,(z-t,bits,act)));t=z
    return events,R

def modelrun(base,tail,F,i,C):
    raw=[0]+[int(v)+1 for v in F];n=len(F);p=s=0;t=0;out=''
    seen=set()
    while True:
        if (p,s) in seen:return False
        seen.add((p,s))
        rec=(base if p<len(raw) else tail).get((s,raw[p] if p<len(raw) else (n,i)))
        if rec is None:return False
        (d,bits,act),nexts=rec;t+=d
        if t>(N+2)**2:return False
        out+=bits
        if act=='accept':return V(F,out)
        if act=='reject':return False
        if act=='return':p=n
        elif act=='R':p+=1
        elif act=='L':p=max(0,p-1)
        s=nexts

def fit(base,tail,events,C):
    s=0
    for lab,record in events:
        r=(base if isinstance(lab,int) else tail).get((s,lab))
        if r is None or r[0]!=record:return False
        s=r[1]
    return True

def tables(labels,reps,C):
    slots=[(s,l) for s in range(C) for l in labels]
    pools=[]
    for s,l in slots:
        pools.append([None]+[(r,v) for r in reps[l] for v in (range(C) if r[2] not in ('accept','reject') else [0])])
    for vals in product(*pools):yield {x:v for x,v in zip(slots,vals) if v is not None}

def learn(e,Fs,C,k):
    H={(F,i):history(e,F,i)[0] for F in Fs for i in range(k)}
    labels={(len(F),i) for F in Fs for i in range(k)}
    reps=defaultdict(set);samples=defaultdict(list);rounds=0
    while True:
        if any(len(v)>C for v in reps.values()):return 'record obstruction',rounds
        pair=None
        for base in tables((0,1,2),reps,C):
            tails={}
            for lab in labels:
                x=next((tt for tt in tables((lab,),reps,C) if all(fit(base,tt,h,C) for h in samples[lab])),None)
                if x is None:break
                tails[lab]=x
            if len(tails)==len(labels):pair=base,tails;break
        if pair is None:return 'model obstruction',rounds
        base,tails=pair
        F=next((F for F in Fs if all(not modelrun(base,tails[len(F),i],F,i,C) for i in range(k))),None)
        if F is None:return 'all covered in finite control',rounds
        i=0;lab=(len(F),i);h=H[F,i]
        assert not fit(base,tails[lab],h,C)
        samples[lab].append(h)
        for l,r in h:reps[l].add(r)
        rounds+=1
        assert rounds<100
# Long stationary work episodes, unit-valued output at actual right wall.
d=8
def delay(s,i,a,b):
    if i==3:return d,a,b,1,1,1,1
    return (s+1)%d,1,2,2 if s==d-1 else 1,2,2,0
e=table(d,delay)
Fs=[cnf([[-1]]),cnf([[1,-1]]),cnf([[-1]])+P]
status,r=learn(e,Fs,1,2);assert status=='all covered in finite control'
ev,rows=history(e,Fs[0],0);assert ev[0][1][0]==d
assert len({z[2] for z in rows[:d]})==d and all(z[4]==0 for z in rows[:d])
# At same raw width, genuine unit formulas require different old tail outputs.
q=9
def sign(s,i,a,b):
    if i==3:return q,a,b,1,1,1,2 if s==7 else 1
    if i==0:return 1,a,b,2,1,1,0
    if s==6:return (7 if i==1 else 8),a,b,2,1,1,0
    return (s+1 if s<6 else s),a,b,2,1,1,0
f=[cnf([[1]]),cnf([[-1]])]
e2=table(q,sign)
status2,r2=learn(e2,f,1,1);assert status2=='record obstruction' and r2==2
print('delay row states',d,'event class',1,'actual finite learner rounds',r,'unit obstruction rounds',r2)
