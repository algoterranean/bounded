from dataclasses import dataclass

def lit(i,s):return ('010' if s else '011')+'100'*i+'101'
def formula(i,j):return '000'+lit(i,1)+lit(j,0)+'001'
def verifies(i,j,w):return len(w)==max(i,j) and (w[i-1]=='1' or w[j-1]=='0')
@dataclass(frozen=True)
class Rec:
    state:object;p:int;x:int;read:int;write:int;move:int;nextx:int;emit:str

def simulate(F,mode,M=3):
    inp='<'+F+'>';n=len(F);p=x=0; tape={};out='';rs=[]
    state=('start',0) if mode=='parser' else ('right',0)
    prefixes={'A':'000'+'010'+'100'*3,'B':'011'+'100'*3,'Z':'001'}
    for t in range(1,(n+2)**2+1):
        phase,k=state; scan=inp[p];z=tape.get(x,0); nxt=state; ip=wm=0; wr=z; emit=''; halt=False
        if mode=='parser':
            if phase=='start':
                assert scan=='<';ip=1;nxt=('A',0)
            elif phase in prefixes:
                target=prefixes[phase];assert scan==target[k];ip=1
                if k+1<len(target):nxt=(phase,k+1)
                elif phase=='Z':nxt=('finish',0)
                else:nxt=('loop'+phase,0)
            elif phase in ('loopA','loopB'):
                ip=1
                if k==0 and scan=='1':nxt=(phase,1)
                elif k==1 and scan=='0':nxt=(phase,2)
                elif k==2 and scan=='0':nxt=(phase,0);emit='1'
                elif k==2 and scan=='1':nxt=('B' if phase=='loopA' else 'Z',0)
                else:raise AssertionError((state,scan))
            elif phase=='finish':
                assert scan=='>';emit='1'
                if k==1:halt=True
                else:nxt=('finish',1)
            else:raise AssertionError(state)
            if scan in '01':assert z==0;wr=1+int(scan);wm=1
        else:
            if phase=='right':
                if scan=='<':ip=1
                elif scan=='>': assert z==0;wm=-1;ip=-1;nxt=('left',0)
                else: assert z==0;wr=1+int(scan);wm=1;ip=1
            elif phase=='left':
                if scan=='<':emit='1';nxt=('end',1);halt=M==1
                else:assert scan in '01' and z==1+int(scan);wm=-1;ip=-1
            elif phase=='end':emit='1';nxt=('end',k+1);halt=k+1==M
            else:raise AssertionError(state)
        nx=max(0,x+wm)
        rs.append(Rec(state,p,x,z,wr,wm,nx,emit));tape[x]=wr;x=nx;p=min(n+1,max(0,p+ip));out+=emit;state=nxt
        if halt:return out,rs
    raise AssertionError('deadline')

def segments(rs,blocks,reps):
    def label(r):
        for j,(p,q) in enumerate(blocks):
            if p<=r.p<q:return j
        return -1
    j=0; ret=[]
    while j<len(rs):
        b=label(rs[j]);k=j+1
        while k<len(rs) and label(rs[k])==b:k+=1
        repeat=1
        if b>=0:
            p,q=blocks[b];assert j>0
            if k<len(rs):
                entering_left=rs[j-1].p<p; exiting_left=rs[k].p<p
                if entering_left!=exiting_left:
                    assert rs[j].state==rs[k].state
                    repeat=reps[b]
                else:assert reps[b]!=0
            else:assert reps[b]!=0
        seg=rs[j:k]
        ret.extend([seg]*repeat);j=k
    return ret

def summary(segment):
    u=segment[0].x;first={};last={};poses=[];walls=[]
    for r in segment:
        y=r.x-u;poses.append(y);poses.append(r.nextx-u)
        if y not in last:first[y]=r.read
        else:assert last[y]==r.read
        last[y]=r.write
        if r.move==-1:walls.append((y,r.nextx==r.x))
    return first,last,min(poses),walls,segment[-1].nextx-u,len(segment),''.join(r.emit for r in segment)

def check(summaries,start=0):
    h=start;mem={};t=0;out=''
    for first,last,minpos,walls,d,L,z in summaries:
        if h+minpos<0:return None
        if any((h+r!=0 if stall else h+r<=0) for r,stall in walls):return None
        if any(mem.get(h+r,0)!=s for r,s in first.items()):return None
        for r,s in last.items():mem[h+r]=s
        h+=d;t+=L;out+=z
    return t,out,h

# Exact-rate loops in two max-name literals; transfer stroke between them.
F=formula(4,4);H=formula(5,3);A=(16,19);B=(34,37)
a,rs=simulate(F,'parser');b,rt=simulate(H,'parser')
assert verifies(4,4,a) and len(F)==len(H) and verifies(5,3,'11111') and not verifies(5,3,b)
ss=segments(rs,[A,B],[2,0]);sums=list(map(summary,ss));computed=check(sums)
assert computed[:2]==(len(rt),b)==(len(rs),a)
for p,q in (A,B):
    j=next(i for i,r in enumerate(rs) if r.p==p);k=next(i for i in range(j,len(rs)) if rs[i].p==q)
    assert rs[j].state==rs[k].state and rs[j].read==rs[k].read and rs[k].x-rs[j].x==3
print('E281 streaming',len(rs),len(rt),a,b,computed[2])
# Reverse transfer is equally certified; the original input length is unchanged.
H2=formula(3,5);b2,rt2=simulate(H2,'parser');computed2=check(list(map(summary,segments(rs,[A,B],[0,2]))))
assert computed2[:2]==(len(rt2),b2)==(len(rs),a) and verifies(3,5,'11111') and not verifies(3,5,b2)
# Synchronized copy-and-return crosses the edited block both ways.
F=formula(3,3);G=formula(4,3);I=(7,10);a,rs=simulate(F,'copy',3);b,rt=simulate(G,'copy',3)
ss=segments(rs,[I],[2]);sums=list(map(summary,ss));computed=check(sums)
assert computed[:2]==(len(rt),b) and len(rt)==len(rs)+6 and verifies(3,3,a) and verifies(4,3,'1111') and not verifies(4,3,b)
# The copied work cells are genuinely demanded during a later return segment.
from copy import deepcopy
bad=deepcopy(sums); idx=next(i for i,z in enumerate(bad) if any(val!=0 for val in z[0].values()));key=next(r for r,val in bad[idx][0].items() if val!=0);bad[idx][0][key]=0
assert check(bad) is None
assert check([({0:0},{0:0},0,[(0,True)],0,1,'')],start=1) is None
print('E281 return',len(rs),len(rt),a,b,computed[2],'bad demand/clip rejected')
