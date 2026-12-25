"""Exact original-source feature traces and compressed-ordinal tape layers."""
import feature536 as f
from itertools import product
from collections import defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
states=f.states+[('delay',)]
ids={v:i for i,v in enumerate(states)};q=len(states)
def rule(s,i,a,b):
    st=states[s]
    if st==('delay',):
        # Return genuine A head to origin and depart actual scanned cell.
        return ids[('scan',f.positions[0],(1,))],a,b,2,0,1,0
    if st[0]=='scan' and st[1]+1==f.positions[0] and i==1:
        # True first tag sign 1: write nonblank at genuine origin, make
        # stationary extra row before moving on, preserving emitted prefix.
        return ids[('delay',)],1,b,1,2,1,2
    z,aa,bb,di,dj,dk,x=f.row(s,i,a,b)
    if z>=f.q:z=q+(z-f.q)
    return z,aa,bb,di,dj,dk,x
e=table(q,rule);q,rows=read_table(e)
L,R,N=f.L,f.R,f.N
def region(i):
    if 0<=i<=len(f.A):return ('raw',i)
    if i<=L:return ('known-left',)
    if i<=L+len(f.B):return ('raw',i)
    if i<=L+R:return ('known-right',)
    return ('tail',)
def init():return 0,0,0,0,(),()
def step(conf,scan,N):
    s,i,j,k,aa,bb=conf;A=dict(aa);B=dict(bb)
    d,aw,bw,di,dj,dk,x=rows[((s*4+scan)*3+A.get(j,0))*3+B.get(k,0)]
    if aw:A[j]=aw
    else:A.pop(j,None)
    if bw:B[k]=bw
    else:B.pop(k,None)
    return (d,min(N+1,max(0,i+di-1)),max(0,j+dj-1),max(0,k+dk-1),
            tuple(sorted(A.items())),tuple(sorted(B.items()))),('' if not x else str(x-1))
def native(G):
    raw=[0]+[int(b)+1 for b in G]+[3];conf=init();t=0
    full=[conf];events=[];out='';chunks=[];st=conf;begin=0
    while t<(len(G)+2)**2:
        conf,emit=step(conf,raw[conf[1]],len(G));t+=1;full.append(conf);out+=emit;chunks.append(emit)
        if conf[0]>=q or region(conf[1])!=region(st[1]):
            events.append((begin,t,st,conf,''.join(chunks)));begin=t;st=conf;chunks=[]
        if conf[0]>=q:break
    assert conf[0]==q and V(G,out)
    return out,events,full
cases=[];atlas=defaultdict(set);elapsed=defaultdict(set)
for x in product((0,1),repeat=f.h):
    left=f.A+cnf([[f.a[i] if x[i] else -f.a[i]] for i in (0,2)])
    right=f.B+cnf([[f.a[1] if x[1] else -f.a[1]]])
    for shared in (False,True):
        rr=right+''.join(f.gate(j,shared) for j in range(f.J))
        G=left+f.pad(L-len(left))+rr+f.pad(R-len(rr))+f.pad(N-L-R)
        out,events,full=native(G);cases.append((G,x,out,events,full))
        for j,(t,u,st,en,S) in enumerate(events):
            atlas[j].add(st[-2:]);elapsed[j].add(t)
        assert len(events)<=len(f.F)+4
        assert out=='01'+f.beta(x)
assert any(len(z)>1 for z in elapsed.values())
assert any(len(z)>1 for z in atlas.values()) and max(map(len,atlas.values()))<=2
def replay(case,atlas,cap):
    G,x,out,events,full=case;raw=[0]+[int(b)+1 for b in G]+[3];conf=init();t=0;qold=0;capture='';rebuilt=[conf];j=0
    beta=f.beta(x);H=(len(G)+2)**2
    while conf[0]<q:
        if j>=cap:return 'traffic',j
        if conf[-2:] not in atlas.get(j,()):return 'chart',j
        start=conf;reg=region(conf[1]);S=''
        # Static local source summary: only scanned symbol or the currently
        # literal known region accessible, never next unknown F symbol.
        if reg[0]=='raw':known={conf[1]:raw[conf[1]]}
        else:known={i:b for i,b in enumerate(raw) if region(i)==reg}
        steps=0
        while t<H:
            assert conf[1] in known
            conf,emit=step(conf,known[conf[1]],len(G));S+=emit;t+=1;steps+=1;rebuilt.append(conf)
            if conf[0]>=q or region(conf[1])!=reg:break
        old=events[j]
        assert (old[0],old[1],old[2],old[3],old[4])==(t-steps,t,start,conf,S)
        E=f.compile_compare(S,qold,f.m,beta)
        assert E is not None
        qold,copy=E;capture+=copy;j+=1
    assert conf[0]==q and qold==f.m+f.v and V(f.F,capture)
    assert rebuilt==full and capture+beta==out
    return 'success',j
rows_total=0;ev_total=0
for C in cases:
    r,j=replay(C,atlas,len(f.F)+4)
    assert r=='success';ev_total+=j;rows_total+=len(C[-1])-1
    r,j=replay(C,atlas,1);assert (r,j)==('traffic',1)
# Pick a real nonblank event-start point and erase exactly that point.
sample=next(C for C in cases if C[1][0]==1)
badj=next(j for j,E in enumerate(sample[3]) if E[2][-2:]!=((),()))
bad={j:set(A) for j,A in atlas.items()};bad[badj].remove(sample[3][badj][2][-2:])
assert replay(sample,bad,len(f.F)+4)==('chart',badj)
print('ordinal atlas:',len(cases),'actual feature traces',rows_total,'old rows',ev_total,'events',len(atlas),'ordinal layers; shifted elapsed layers',sum(len(z)>1 for z in elapsed.values()),'first chart and traffic escapes verified')
