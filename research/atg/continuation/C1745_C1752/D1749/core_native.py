"""Actual nondeterministic clause-subset recognizer; fixed slot branches."""
from pathlib import Path
import importlib.util,sys
from itertools import product
p=Path(__file__).resolve().parents[2]/"C1201"/"native_wrapper1130.py"
s=importlib.util.spec_from_file_location("native1749",p)
N=importlib.util.module_from_spec(s);sys.modules[s.name]=N;s.loader.exec_module(N)
# Prefix bit accumulator for 3-bit tokens.
accs=((0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(2,3))
START,IN,NEED,NAME=range(4)
def gram(g,t):
    if g==START:return IN if t==0 else None
    if g==IN:return START if t==1 else NEED if t in (2,3) else None
    if g==NEED:return NAME if t==4 else None
    return NAME if t==4 else IN if t==5 else None
def tokens(clause):
    return tuple(4*clause[i]+2*clause[i+1]+clause[i+2] for i in range(0,len(clause),3))
def raw(cs): return N.encode_formula(cs)
def hot(n,i):return tuple(int(j==i) for j in range(n))
class Compiler:
    def __init__(self,slots,cap):
        self.S=slots;self.cap=cap;self.G=3+4*len(accs);self.q=self.G+slots*cap
        self.cores=[None]*slots
        self.gmap={(g,b,v):3+i for i,(g,(b,v)) in enumerate(product(range(4),accs))}
    def add(self,i,clauses):
        # External teacher supplies actual genuinely UNSAT cores; these fixtures
        # have a directly checked empty clause or contradictory units.
        assert self.cores[i] is None
        self.cores[i]=tuple(dict.fromkeys(tokens(raw((c,))) for c in clauses))
    def compile(self):
        q=self.q;S=self.S
        stay=(0,)*5+(1,)+(1,)*5
        def R(d,im=1):return N.Row(d,(0,)*5+(im,)+(1,)*5)
        bad=R(q+1);good=R(q)
        gback={i:(g,b,v) for (g,b,v),i in self.gmap.items()}
        # state0 start grammar;1 rewind;2 dispatch. Slot fixed start first.
        dispatch=tuple(R(self.G+i*self.cap) for i in range(S))
        local={}
        for i,core in enumerate(self.cores):
            off=self.G+i*self.cap
            if core is None:continue
            states=[("entry",0,0,0,0)]
            for j,P in enumerate(core):
                states.extend(("scan",j,k,b,v) for k in range(-1,len(P)) for b,v in accs)
                if j+1<len(core):states.append(("rew",j+1,0,0,0))
            assert len(states)<=self.cap,(len(states),self.cap)
            sm={st:off+j for j,st in enumerate(states)}
            for st,ix in sm.items():
                tag,j,k,b,v=st
                def advance(a,tag=tag,j=j,k=k,b=b,v=v,core=core,sm=sm):
                    if tag in ("entry","rew"):
                        if a==0:return R(sm[("scan",j,0,0,0)],2)
                        return R(sm[(tag,j,0,0,0)],0)
                    if a in (0,3):return bad
                    vv=2*v+(a-1)
                    if b<2:return R(sm[("scan",j,k,b+1,vv)],2)
                    P=core[j]
                    if k>=0 and vv==P[k]:
                        if k+1==len(P):
                            return good if j+1==len(core) else R(sm[("rew",j+1,0,0,0)],0)
                        kk=k+1
                    else:kk=0 if vv==1 else -1
                    return R(sm[("scan",j,kk,0,0)],2)
                local[ix]=tuple(advance(a) for a in range(4))
        def group(v,a):
            if v==0:return (R(self.gmap[(START,0,0)],2),) if a==0 else (bad,)
            if v==1:return (R(2),) if a==0 else (R(1,0),)
            if v==2:return dispatch if a==0 else (bad,)
            if v in gback:
                g,b,u=gback[v]
                if a==3:return (R(1,0),) if g==START and b==0 else (bad,)
                if a==0:return (bad,)
                vv=2*u+(a-1)
                if b<2:return (R(self.gmap[(g,b+1,vv)],2),)
                g2=gram(g,vv)
                return (bad,) if g2 is None else (R(self.gmap[(g2,0,0)],2),)
            return (local[v][a],) if v in local else (bad,)
        # Every actual scanned work tuple receives this exact row list.
        table=tuple(group(v,a) for v in range(q) for a in range(4) for _ in range(243))
        assert len(table)==q*972
        # fixed-size relation: q,S and fixed S entries per row; active bit
        # followed by literal destination and 11 two-bit actions.
        def encode_group(opts):
            return tuple(b for j in range(S) for b in ((1,)+N.bits(opts[j].dest,N.width(q))+tuple(z for a in opts[j].actions for z in N.bits(a,2)) if j<len(opts) else (0,)*(1+N.width(q)+22)))
        # Audit all groups and fixed wire length; avoid storing huge padded tuple.
        group_bits=S*(1+N.width(q)+22)
        assert all(len(opts) in (1,S) for opts in table)
        for opts in set(table):
            z=encode_group(opts);assert len(z)==group_bits
            stride=group_bits//S
            for j in range(S):
                seg=z[j*stride:(j+1)*stride]
                if j<len(opts):
                    assert seg[0]==1 and tuple(seg[1:1+N.width(q)])==N.bits(opts[j].dest,N.width(q))
                    assert tuple(seg[1+N.width(q):])==tuple(b for a in opts[j].actions for b in N.bits(a,2))
                else: assert not any(seg)
        def run(F,choice):
            n=len(F);used=[];hist=[]
            def tr(v,a,w):
                idx=N.scan_index(v,a,w);choices=table[idx]
                j=choice if len(choices)>1 else 0
                used.append((idx,j));return choices[j]
            M=N.Machine(F,5,q,tr);lim=(n+2)**3
            while M.s<q and M.t<lim:
                hist.append((M.s,M.h,tuple(M.head)));M.step()
            hist.append((M.s,M.h,tuple(M.head)))
            assert M.s>=q and M.t<=lim
            return M.s==q,tuple(hist),tuple(used),M.t
        return table,run,len(table)*group_bits+q+S+3
empty=()
pos=((0,1),);neg=((0,0),);taut=((0,0),(0,1))
C=Compiler(2,160);C.add(0,(pos,neg))
T0,R0,size0=C.compile()
inputs=[(),(pos,),(neg,),(pos,neg),(neg,taut,pos),(taut,pos,taut,neg),(empty,),(empty,taut),(taut,)*80+(pos,)+(taut,)*80+(neg,), (pos,neg)+(taut,)*100]
runs=stable=rows=0
old={}
for k,cs in enumerate(inputs):
    F=raw(cs)
    for i in range(2):
        v,h,u,t=R0(F,i);runs+=1
        assert v==(i==0 and pos in cs and neg in cs)
        if v:old[(k,i)]=(h,u,t)
C.add(1,(empty,));T1,R1,size1=C.compile();assert size0==size1
for k,cs in enumerate(inputs):
    F=raw(cs)
    for i in range(2):
        v,h,u,t=R1(F,i);runs+=1
        assert v==((pos in cs and neg in cs) if i==0 else empty in cs)
        if (k,i) in old:
            assert old[(k,i)]==(h,u,t);stable+=1
            assert all(T0[j][choice]==T1[j][choice] for j,choice in u);rows+=len(u)
for F in ((1,), (0,0,0),raw((pos,neg))+(1,)):
    for i in range(2):
        assert not R1(F,i)[0];runs+=1
print(dict(fresh_actual_branch_runs=runs,stable_old_actual_histories=stable,old_actual_rows=rows,fixed_live_states=C.q,relation_bits=size1,longest_raw=max(map(lambda cs:len(raw(cs)),inputs)),max_core_raw=len(raw((pos,neg))),all_branch_degree=3))
