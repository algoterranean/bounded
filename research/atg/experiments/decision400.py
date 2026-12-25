"""D400 physical five-work-tape schedule and verifier control.
Uses explicit unit row actions; compiler code generation and V0 proof are not mechanized."""
from pathlib import Path
from random import Random
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,V,cnf

def wrapper(e,F):
    parsed=read_table(e)
    if parsed is None:return False,0,0
    q,rs=parsed; N=len(F)+2;Q=N*N
    raw=[0]+[int(x)+1 for x in F]+[3]
    heads=[0]*6; W=[{} for _ in range(5)]
    t=0;u=0; checkpoints=0
    def scan(k):
        return raw[heads[0]] if k==0 else W[k-1].get(heads[k],0)
    def tick(moves={},writes={}):
        nonlocal t
        for k,x in writes.items():
            if x:W[k-1][heads[k]]=x
            else:W[k-1].pop(heads[k],None)
        for k,d in moves.items():
            heads[k]=max(0,heads[k]+d)
            if k==0:heads[k]=min(N-1,heads[k])
        t+=1
    tick({3:1,4:1,5:1})
    for _ in range(N):
        tick({0:1,4:1,5:1},{4:1,5:1})
    tick({0:-1,4:-1,5:-1})
    for _ in range(N):
        assert scan(4)==scan(5)==1
        tick({0:-1,4:-1,5:-1})
    assert heads==[0,0,0,1,0,0]
    tick({4:1,5:1})
    S=2*N+3;L=2*N+2;assert t==S
    # Independent original relevant configuration.
    refheads=[0,0,0]; reftapes=[{},{}];refstate=0;refout=''
    for i in range(N):
        for j in range(1,N+1):
            assert scan(4)==scan(5)==1
            if u<q:
                d,wa,wb,di,dj,dk,x=rs[((u*4+scan(0))*3+scan(1))*3+scan(2)]
                moves={0:di-1,1:dj-1,2:dk-1,4:1};writes={1:wa,2:wb}
                if x:moves[3]=1;writes[3]=x
                tick(moves,writes);u=d
            else:tick({4:1})
            if refstate<q:
                d,wa,wb,di,dj,dk,x=rs[((refstate*4+raw[refheads[0]])*3+reftapes[0].get(refheads[1],0))*3+reftapes[1].get(refheads[2],0)]
                for k,v in enumerate((wa,wb)):
                    if v:reftapes[k][refheads[k+1]]=v
                    else:reftapes[k].pop(refheads[k+1],None)
                refheads=[max(0,h+a-1) for h,a in zip(refheads,(di,dj,dk))]
                refheads[0]=min(N-1,refheads[0]);refstate=d
                if x:refout+=str(x-1)
            assert t==S+i*L+j
            assert u==refstate and heads[:3]==refheads and W[:2]==reftapes
            assert heads[3]==len(refout)+1 and W[2]=={k+1:int(x)+1 for k,x in enumerate(refout)}
            checkpoints+=1
        assert scan(4)==0
        tick({4:-1})
        for _ in range(N):
            assert scan(4)==1
            tick({4:-1})
        assert scan(4)==0
        tick({4:1,5:1})
    assert t==S+N*L and scan(5)==0 and checkpoints==Q
    if u!=q:
        tick();return False,t,checkpoints
    tick({0:-1,3:-1})
    while scan(0)!=0 or scan(3)!=0:
        moves={}
        if scan(0)!=0:moves[0]=-1
        if scan(3)!=0:moves[3]=-1
        tick(moves)
    assert heads[0]==heads[3]==0
    tick({3:1});empty=(scan(3)==0);tick({3:-1})
    tick({0:1})
    stage='out';sign=None;clause=False;maxseen=False;seen=False
    def finish(ans):
        tick()
        assert t<=N**14
        return ans,t,checkpoints
    while scan(0)!=3:
        tok=0;seen=True
        for _ in range(3):
            x=scan(0)
            if x not in (1,2):return finish(False)
            tok=2*tok+x-1;tick({0:1})
        if stage=='out':
            if tok!=0:return finish(False)
            clause=False;stage='clause';tick()
        elif stage=='clause':
            if tok==1:
                if not clause:return finish(False)
                stage='out';tick()
            elif tok in (2,3):
                sign=tok;stage='first';assert heads[3]==0;tick()
            else:return finish(False)
        elif stage in ('first','strokes'):
            if tok==4:
                tick({3:1})
                if scan(3)==0:return finish(False)
                stage='strokes'
            elif tok==5 and stage=='strokes':
                clause |= (scan(3)==2)==(sign==2)
                tick({3:1})
                if scan(3)==0:
                    maxseen=True;tick({3:-1})
                while scan(3)!=0:tick({3:-1})
                assert heads[3]==0;stage='clause';tick()
            else:return finish(False)
    return finish(stage=='out' and (maxseen or (not seen and empty)))

rng=Random(400)
def reject(s,i,a,b):return 2,a,b,1,1,1,0
def accept_empty(s,i,a,b):return 1,a,b,1,1,1,0
def accept_0(s,i,a,b):return 1,a,b,1,1,1,1
def accept_1(s,i,a,b):return 1,a,b,1,1,1,2
def accept_01(s,i,a,b):return (1,a,b,1,1,1,1) if s==0 else (2,a,b,1,1,1,2)
tables=[table(1,fn) for fn in (reject,accept_empty,accept_0,accept_1)]+[table(2,accept_01)]
for _ in range(10):
    q=3
    rows={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),rng.randrange(3),rng.randrange(3),rng.randrange(3),rng.randrange(3)) for s,i,a,b in product(range(q),range(4),range(3),range(3))}
    tables.append(table(q,lambda s,i,a,b:rows[s,i,a,b]))
Fs=['','0','000','000001',cnf([[1]]),cnf([[-1]]),cnf([[-1],[2]]),cnf([[2]]),cnf([[1,-1]])]
tests=checkpoints=yes=0
for e,F in product(tables,Fs):
    ans,t,k=wrapper(e,F);old=run(e,F)
    assert ans==(old[0] and V(F,old[1]))
    tests+=1;checkpoints+=k;yes+=ans
print('physical decision wrappers',tests,'projected original checkpoints',checkpoints,'verified YES',yes)
