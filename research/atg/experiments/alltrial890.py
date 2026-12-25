#!/usr/bin/env python3
"""Literal native checkpoint fixture: exact frozen virtual ordinals and learned aggregate."""
from pathlib import Path
from itertools import product
from runpy import run_path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
lib=run_path(str(Path(__file__).with_name('recurrence885.py')))
learn,solve,extend,power_apply=(lib[x] for x in ('learn','solve','extend','power_apply'))
r,c=5,2
programs=[(ell,bits) for ell in range(r//c+1) for bits in product((0,1),repeat=ell)]
states=[];rows={};checkpoints={};start_labels=[]
def add(label):
    s=len(states);states.append(label);return s
def setrow(s,d,wa=None,wb=None,di=1,da=1,db=1,x=0,toggle=False):
    def act(i,a,b):
        aa=3-a if toggle and a in (1,2) else a if wa is None else wa
        return (d,aa,b if wb is None else wb,di,da,db,x)
    rows[s]=act
for j,(ell,p) in enumerate(programs):
    S=2**(r-c*ell);tau=min(S,1+j%5)
    init=add(('init',j));start_labels.append(init)
    if j:setrow(prev,init,wa=0,wb=0)
    cps=[add(('checkpoint',j,t)) for t in range(S+1)]
    checkpoints[j]=(cps,S,tau)
    setrow(init,cps[0],wa=1)
    for t in range(S):
        upd=add(('update',j,t))
        # The virtual observation is stored in true work cell A[0].
        # After virtual halt do not change it, while outer stage labels advance.
        setrow(cps[t],upd)
        if (j+t)%2:
            dummy1=add(('scratch',j,t));dummy2=add(('clear',j,t))
            setrow(upd,dummy1,toggle=t<tau,wb=2,db=2)
            setrow(dummy1,dummy2,wb=1,db=0)
            # erase origin and right scratch cell in a fixed tiny rewind
            d3=add(('clear-right',j,t));d4=add(('return',j,t))
            setrow(dummy2,d3,wb=0,db=2)
            setrow(d3,d4,wb=0,db=0)
            setrow(d4,cps[t+1])
        else:setrow(upd,cps[t+1],toggle=t<tau)
    prev=add(('end',j));setrow(cps[-1],prev)
q=len(states);setrow(prev,q+1,wa=0,wb=0)
E=table(q,lambda s,i,a,b:rows[s](i,a,b));parsed=read_table(E);assert parsed and parsed[0]==q
F=cnf([[1],[-2]]);assert V(F,'10')
tape=[0]+[int(x)+1 for x in F]+[3]
A={};B={};s=i=j=k=0;out=[];H=[]
for step in range(1,(len(F)+2)**2+1):
    H.append((s,i,j,k,dict(A),dict(B)))
    ns,aw,bw,di,dj,dk,x=parsed[1][((s*4+tape[i])*3+A.get(j,0))*3+B.get(k,0)]
    A[j]=aw;B[k]=bw;i=min(len(tape)-1,max(0,i+di-1));j=max(0,j+dj-1);k=max(0,k+dk-1)
    if x:out.append(x)
    s=ns
    if s>=q:break
assert s==q+1 and not out
idx={row[0]:row for row in H}
nlearn=ndirect=nsteps=0;total_sum=0;true_sum=0
for j,(cps,S,tau) in checkpoints.items():
    vals=[]
    for st in cps:
        row=idx[st]
        assert row[1:4]==(0,0,0)
        vals.append([row[4][0]-1])
    assert len(vals)==S+1 and len({v[0] for v in vals[tau:]})==1
    # True finite common recurrence order upper bound tau+1.
    order=None
    for z in range(1,len(vals)+1):
        A0=[[vals[t+i][0] for i in range(z)] for t in range(len(vals)-z)]
        b0=[vals[t+z][0] for t in range(len(vals)-z)]
        if solve(A0,b0,2,z) is not None:order=z;break
    assert order is not None and order<=tau+1
    R=6
    if len(vals)>=2*R:
        g=learn(vals[:2*R],R,2);a=len(g)-1
        assert extend(vals[:a],g,len(vals),2,1)==vals
        if a:
            M=[[0]*(a+1) for _ in range(a+1)]
            for i in range(a-1):M[i][i+1]=1
            M[a-1][:a]=[-x%2 for x in g[:a]];M[a][0]=M[a][a]=1
            z=power_apply(M,len(vals),[v[0] for v in vals[:a]]+[0],2)
            v_sum=z[-1]
        else:v_sum=0
        nlearn+=1
    else:
        v_sum=sum(v[0] for v in vals)%2;ndirect+=1
    true_sum^=sum(v[0] for v in vals)%2;total_sum^=v_sum;nsteps+=len(vals)
assert total_sum==true_sum
print('E890',len(programs),'actual literal trial fixtures',nsteps,'virtual checkpoint rows',len(H),'physical rows',nlearn,'learned',ndirect,'direct; aggregate PASS')
