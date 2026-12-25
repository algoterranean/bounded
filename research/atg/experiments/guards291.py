from dataclasses import dataclass
from collections import defaultdict
from itertools import product

def unit(i,x):return '000'+('010' if x else '011')+'100'*i+'101001'
def formula(x,y):return unit(1,x)+unit(2,y)
CUT=len(unit(1,0)); assert CUT==15
# Native finite state template. Blank=0, bit symbols 1 and 2.
# State (phase/index, remembered sign) can be unrolled into ordinary states.
# Every action explicitly writes two trits and gives three moves and emit.
def action(state,scan,a,b):
    p,r=state; nw1=nw2=0; im=wm=zm=0;emit='';halt=False
    if p==0:
        assert scan=='<';im=1;wm=1;nxt=(1,-1)
    elif 1<=p<=5:
        assert scan in '01';im=1;nxt=(p+1,-1)
    elif p==6:
        assert scan in '01';r=1-int(scan);nw1=1+r;emit=str(r);im=1;nxt=(7,r)
    elif p==7:
        assert scan in '01';nw1=1+r;emit=str(r);wm=-1;im=1;nxt=(8,-1)
    elif 8<=p<=15:
        assert scan in '01';im=1;nxt=(p+1,-1)
    elif p==16:
        assert scan in '01';im=1;wm=1;nxt=(17,-1)
    elif p==17:
        assert scan in '01';im=1;wm=-1;nxt=(18,-1) # erases dead history at first read
    elif p==18:
        if scan=='>':halt=True;nxt=(-1,-1)
        else:im=1;nxt=(18,-1)
    else:raise AssertionError(state)
    return nw1,nw2,im,wm,zm,emit,nxt,halt
@dataclass
class Phase:
    state:tuple;heads:tuple;start:list;D:set;W:set;ell:int;end:list;actions:list

def trace(F,free=True):
    x='<'+F+'>';p=h1=h2=0;state=(0,-1);tape=[{},{}];ph=[];out='';D=set();W=set();acts=[];ell=0
    st=state;start=[{},{}];heads=(h1,h2)
    for t in range(1,(len(F)+2)**2+1):
        a,b=tape[0].get(h1,0),tape[1].get(h2,0);scan=x[p];act=action(state,scan,a,b)
        good=set()
        if free:
            options=[]
            for mask in [(0,1),(0,),(1,),()]:
                choices=[range(3) if i in mask else [z] for i,z in enumerate((a,b))]
                if all(action(state,scan,*zs)==act for zs in product(*choices)):
                    good=set(mask);break
        for i,h in enumerate((h1,h2)):
            key=(i,h)
            if key not in W and i not in good:D.add(key)
            W.add(key)
        wr1,wr2,im,wm,zm,emit,nxt,halt=act
        tape[0][h1]=wr1;tape[1][h2]=wr2;out+=emit;ell+=len(emit);acts.append(act)
        oldp=p;p=max(0,min(len(x)-1,p+im));h1=max(0,h1+wm);h2=max(0,h2+zm);state=nxt
        if (oldp<=CUT<p or p<=CUT<oldp) and not halt or halt:
            ph.append(Phase(st,heads,start,D,W,ell,[d.copy() for d in tape],acts))
            st=state;heads=(h1,h2);start=[d.copy() for d in tape];D=set();W=set();ell=0;acts=[]
        if halt:return out,ph,t
    raise AssertionError('deadline')

def guards(P):
    c=len(P[0]);G=[set() for _ in range(c+1)]
    for j in reversed(range(c)):
        for p in P:G[j]|=p[j].D|(G[j+1]-p[j].W)
    return G

def values(p,G,j):return tuple(p[j].start[i].get(h,0) for i,h in sorted(G[j]))
F0=formula(0,0);F1=formula(1,1);H=formula(0,1)
a,P0,t0=trace(F0);b,P1,t1=trace(F1);c,PH,tH=trace(H)
assert (a,b,c)==('00','11','00') and len(F0)==len(F1)==len(H) and c!='01'
assert [(x.state,x.heads,x.ell) for x in P0]==[(x.state,x.heads,x.ell) for x in P1]
assert P0[1].start[0][1]!=P1[1].start[0][1] and (0,1) in P0[1].W
G=guards([P0,P1]);assert G[1]==set() and values(P0,G,1)==values(P1,G,1)
_,N0,_=trace(F0,free=False);_,N1,_=trace(F1,free=False);GN=guards([N0,N1]);assert (0,1) in GN[1] and values(N0,GN,1)!=values(N1,GN,1)
assert PH[0].actions==P0[0].actions and PH[1].actions==P1[1].actions and tH==len(P0[0].actions)+len(P1[1].actions)
print('E291 guard splice',len(F0),tH,a,b,c,'free guard',len(G[1]),'literal guard',len(GN[1]))
# Backwards latent-cell propagation: phase 2 demands x; phase 1 alternative
# does not write it, so phase-1 start guard must retain it.
cell=(0,9)
class Tiny:
    def __init__(self,D,W):self.D=set(D);self.W=set(W)
Q=[[Tiny([], [cell]),Tiny([], []),Tiny([cell],[cell])], [Tiny([], [cell]),Tiny([], [cell]),Tiny([cell],[cell])]]
L=guards(Q);assert cell in L[2] and cell in L[1] and cell not in L[0]
print('E291 latent guard propagation',[len(g) for g in L])
