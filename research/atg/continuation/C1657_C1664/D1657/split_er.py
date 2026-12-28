"""Actual prefix frozen-key proof split, with one crossing extension input."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("split1657",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
A=Q.A;enc=Q.enc;mark=Q.mark;verify=Q.verify
m=6
T=enc(tuple(((i,0),(i,1)) for i in range(m)))
K0=enc(((),))
K1=enc((((0,1),),((0,0),)))
E,run,_=Q.literal_lookup(((T,1),))
for F in (T,K0,K1):
    yes,steps=run(F);assert yes and steps<=len(F)+1
# Actual source: choose K1 iff first genuine marked T witness bit0=1,
# choose K0 for valid bit0=0, otherwise T. Every actual Q pair fails.
controls=0;passing_prefixes=0
for a in product((0,1),repeat=m+1):
    q1=verify(T,a);F=K1 if q1 and a[0] else K0 if q1 else T
    # A real valid K1 prefix has hidden other m-1 bits, all arbitrary.
    if F==K1:passing_prefixes+=1
    for b in ((),mark((0,)),mark((1,))):
        q2=verify(F,b)
        assert not(q1 and q2);controls+=1
# Frozen K1: h1=true (plus other arbitrary prefix assignment bits).
# w positive and negative units. Joint proof deliberately mixes via z=h1&w.
h=1;w=m+1;z=m+2
C=[frozenset((h,)),frozenset((w,)),frozenset((-w,))]
pi=[["e",h,w],["r",5,0,-h],["r",6,1,-w],
    ["r",4,2,w],["r",7,8,z]]
assert A.check_er(m+1,C,pi)
# Exact symbolic restricted proof: select subclause by side, no SAT oracle.
# Produce actual A1518 ER rows in W-only lane, preserving own new numbers.
W0=[frozenset((1,)),frozenset((-1,))]
def extract(bit,initial_W=W0,initial_n=1,base_ids=(0,1)):
    base=list(initial_W);out=[];rows=list(C);refs={};tags={}
    W={w,z};fixed={h:bit};vm={w:1,z:initial_n+1}
    # Build restricted proof rows by local pruning; H proof row IDs abstract.
    def restricted(c):
        if any(abs(l) in fixed and fixed[abs(l)]==(l>0) for l in c):return None
        return frozenset(l for l in c if abs(l) not in fixed)
    def mapped(c):return frozenset(vm[abs(l)]*(1 if l>0 else -1) for l in c)
    projected=list(base);H=[]
    def register(i,c,side,ref):
        r=restricted(rows[i]);assert r is not None and c<=r
        refs[i]=(side,c,ref)
    # H initial clause h; wrong advice yields empty H, no output.
    h0=restricted(C[0])
    if h0 is not None:register(0,h0,"H",0);H.append(h0)
    register(1,C[1],"W",base_ids[0]);register(2,C[2],"W",base_ids[1])
    # On bits 1 and 0, z=h&w becomes respectively z=w and z=false.
    out.append(["e",1,1 if bit else -1])
    zz=initial_n+1
    projected += [frozenset((-zz,1)),frozenset((-zz,1 if bit else -1)),
                  frozenset((zz,-1,-(1 if bit else -1)))]
    i0=len(base)
    ext=[frozenset((-z,h)),frozenset((-z,w)),frozenset((z,-h,-w))]
    rows+=ext
    if bit:
        register(4,ext[1],"W",i0)
        register(5,frozenset((z,-w)),"W",i0+2)
    else:
        # derive not z from z=w AND not w
        out.append(["r",i0,i0+1,1]);projected.append(frozenset((-zz,)))
        register(3,frozenset((-z,)),"W",len(projected)-1)
        register(4,ext[1],"W",i0)
    for _,i,j,l in pi[1:]:
        c=(rows[i]-{l})|(rows[j]-{-l});rows.append(c);k=len(rows)-1
        r=restricted(c)
        if r is None:continue
        ri,rj=refs.get(i),refs.get(j)
        # a surviving restricted parent that lacks its pivot subsumes child.
        if ri is not None and ri[1]<=r:
            register(k,ri[1],ri[0],ri[2]);continue
        if rj is not None and rj[1]<=r:
            register(k,rj[1],rj[0],rj[2]);continue
        assert ri is not None and rj is not None
        assert ri[0]==rj[0] and l in ri[1] and -l in rj[1]
        sub=(ri[1]-{l})|(rj[1]-{-l})
        if ri[0]=="W":
            ll=vm[abs(l)]*(1 if l>0 else -1)
            out.append(["r",ri[2],rj[2],ll]);projected.append(mapped(sub))
            register(k,sub,"W",len(projected)-1)
        else:
            H.append(sub);register(k,sub,"H",len(H)-1)
    assert refs[len(rows)-1][1]==frozenset()
    if refs[len(rows)-1][0]=="H":return None
    assert A.check_er(initial_n,base,out)
    return out
pp=extract(True);assert pp is not None and A.check_er(1,W0,pp)
assert extract(False) is None
# Compose extracted refutation directly into exact D1609 relative
# counterexample lane, reindexing fresh extension beyond original gates.
B=Q.R.target(K1,0)
Tdummy={"g":[["0"]],"o":[2]*(1+Q.width(Q.parse(B)))}
n,cc=A.counterexample(K1,(B,),(False,),Tdummy)
rr=extract(True,cc,n,(0,1));assert rr is not None and A.check_er(n,cc,rr)
print(dict(code_bits=len(E),native_runs=3,source_controls=controls,
           actual_frozen_passing_prefixes=passing_prefixes,
           hidden_assignment_bits=m,crossing_advice_bits=1,joint_ER_steps=len(pi),
           extracted_ER_steps=len(pp),accepted_relative_ER_steps=len(rr),
           wrong_advice_rejected=True))
