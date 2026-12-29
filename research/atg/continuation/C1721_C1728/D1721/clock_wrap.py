"""Actual nondeterministic D400-style product timer relation, no universal interpreter."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1201"/"native_wrapper1130.py"
sp=importlib.util.spec_from_file_location("native1721",P)
N=importlib.util.module_from_spec(sp);sys.modules[sp.name]=N;sp.loader.exec_module(N)
# Actual 3-work-tape source relation: at first step choose accept,
# reject, or a physically moving infinite branch. All later source
# rows deterministic; test projection/freeze under exactly Q steps.
q=2;H=6;QW=H*(q+2)
INIT,FILL,RI,RW,SIM,RESET=range(H)
def src(u,a,w):
    if u==0:
        return ((q,w,1,(1,1,1)),(q+1,w,1,(1,1,1)),
                (1,(1,w[1],w[2]),2,(2,1,1)))
    if u==1:return ((1,(2,w[1],w[2]),2,(2,1,1)),)
    return ((u,w,1,(1,1,1)),)
def state(ph,u):return ph*(q+2)+u
def rows(s,a,w):
    ph,u=divmod(s,q+2);old=w[:3];i,j=w[3:]
    def R(ph2,u2,ws=old,im=1,wm=(1,1,1),cw=(i,j),cm=(1,1)):
        return N.Row(state(ph2,u2),ws+cw+(im,)+wm+cm)
    if ph==INIT:return (R(FILL,u,cm=(2,2)),)
    if ph==FILL:return (R(RI if a==3 else FILL,u,im=1 if a==3 else 2,cw=(1,1),cm=(2,2)),)
    if ph==RI:return (R(RW,u,im=0,cm=(0,0)),)
    if ph==RW:
        if i==0 and j==0:return (R(SIM,u,cm=(2,2)),)
        return (R(RW,u,im=0,cm=(0,0)),)
    if ph==SIM:
        if j==0:return (N.Row(QW if u==q else QW+1,w+(1,)*6),)
        if i==0:return (R(RESET,u,cm=(0,1)),)
        return tuple(R(SIM,v,ws,im,wm,cm=(2,1)) for v,ws,im,wm in src(u,a,old))
    if ph==RESET:
        return (R(SIM,u,cm=(2,2)) if i==0 else R(RESET,u,cm=(0,1)),)
    raise AssertionError
table=tuple(rows(s,a,w) for s in range(QW) for a in range(4) for w in product(range(3),repeat=5))
assert len(table)==QW*972
runs=checks=0
def source_snap(u,h,heads,tapes):return (u,h,tuple(heads),tuple(tuple(sorted((i,v) for i,v in t.items() if v)) for t in tapes))
def projection(M):
    return source_snap(M.s%(q+2),M.h,M.head[:3],M.tapes[:3])
for n in range(5):
    F=tuple(i%2 for i in range(n));Nn=n+2;Q=Nn*Nn;S=2*Nn+3;L=2*Nn+2
    for branch in (0,1,2):
        selected=[0];calls=[0]
        def trans(s,a,w):
            opts=table[N.scan_index(s,a,w)]
            if len(opts)>1:calls[0]+=1;return opts[branch]
            return opts[0]
        M=N.Machine(F,5,QW,trans)
        hist=[]
        while M.s<QW:hist.append(projection(M));M.step()
        assert M.s==QW+int(branch!=0) and calls[0]==1
        assert M.t==S+Nn*L+1 and M.t<=Nn**6
        # Actual source local execution/freeze, compare all Q checkpoints.
        u=0;h=0;heads=[0]*3;tapes=[{} for _ in range(3)]
        assert hist[S]==source_snap(u,h,heads,tapes)
        for h0 in range(Q):
            a=N.read_input(F,h);w=tuple(t.get(p,0) for t,p in zip(tapes,heads))
            opts=src(u,a,w);v,ws,im,wm=opts[branch if h0==0 else 0]
            u=v;h=min(len(F)+1,N.move(h,im))
            for i in range(3):
                tapes[i][heads[i]]=ws[i];heads[i]=N.move(heads[i],wm[i])
            i,j=divmod(h0,Nn)
            c=S+i*L+j+1
            assert hist[c]==source_snap(u,h,heads,tapes);checks+=1
        runs+=1
print(dict(wrapper_live_states=QW,scan_groups=len(table),permitted_rows=sum(map(len,table)),
           real_nondet_branch_runs=runs,exact_source_checkpoints=checks,
           uniform_elapsed_bound_degree=6,timeout_branch_rejected=True))
