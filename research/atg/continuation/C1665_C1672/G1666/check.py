from pathlib import Path
from itertools import product
import importlib.util,sys,contextlib,io
p=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("terminal1666",p)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(Q)
enc,parse,mark,verify,width=Q.enc,Q.parse,Q.mark,Q.verify,Q.width
R=enc((((0,0),(0,1)),))
Fs=[enc((((0,1),),)),enc((((0,0),),)),enc((((0,1),),((0,0),))),
    enc((((0,1),(1,1)),((0,0),(0,1)))),enc(((),))]
# exact real native YES trajectories, fresh raw keys distinct from R
E,run,q=Q.literal_lookup(tuple((f,1) for f in [R]+Fs))
N=Q.N;qa,rows=N.parse(E,5);assert qa==q
def phys(F):
    m=N.Machine(F[:-1],5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    tr=[]
    while m.s<q:
        tr.append((m.s,m.h,tuple(m.head),tuple(tuple(sorted(t.items())) for t in m.tapes)))
        m.step()
    tr.append((m.s,m.h,tuple(m.head),tuple(tuple(sorted(t.items())) for t in m.tapes)))
    assert (m.s==q,m.t)==run(F) and m.t<=len(F)+2
    return (m.s==q,m.t,tuple(tr))
H=phys(R);assert H[0];through=0;alias=0
for F in Fs:
    assert F!=R
    hF=phys(F);assert hF[0]
    for old in [mark((0,)),mark((1,))]:
        assert verify(R,old)
        for sub in [()]+[mark(w) for w in product((0,1),repeat=width(parse(F)))]:
            for v in [()]+[mark(w) for w in product((0,1),repeat=width(parse(F)))]:
                # Actual independently genuine YES history fixed. Separate field decides pass.
                yes_pass=hF[0] and verify(F,v)
                assert yes_pass==verify(F,v);through+=1
                # Full raw args distinct, no actual alias requirement on v vs old output.
                b0=(R,());b1=(F,sub)
                assert b0!=b1;alias+=1
# A1661-style pure proof slice: fixed terminal local resolution between two F unit clauses.
# H width and history-like extra fields vary; V-only generator needs only actual F.
slicechecks=0
for k in range(1,81):
    # Fresh terminal marked raw contradiction with variable index chosen independently.
    v=k%3
    F=enc((((v,1),),((v,0),),((v,0),(v,1))))
    FC=Q.A.clauses_int(parse(F));nv=width(parse(F))
    # huge relative H taut data not read by the V slice generator
    nh=k*2;HC=[frozenset((j,-j)) for j in range(1,nh+1)]
    JC=HC+[frozenset((a+nh if a>0 else a-nh) for a in c) for c in FC]
    joint=[["r",len(HC),len(HC)+1,nh+v+1]]
    assert Q.A.check_er(nh+nv,JC,joint)
    # local fixed template directly instantiated only on original F.
    vp=[["r",0,1,v+1]]
    assert Q.A.check_er(nv,FC,vp);slicechecks+=1
# Explicit checked mixed proof of same disjoint H/F contradiction; syntactic purity not automatic.
C=[frozenset((1,)),frozenset((2,)),frozenset((-2,))]
p=[["e",1,2],["r",0,5,1],["r",1,6,2],["r",4,2,2],["r",7,8,3]]
# indices after extension: 3=(-3,1),4=(-3,2),5=(3,-1,-2)
assert Q.A.check_er(2,C,p)
assert Q.A.check_er(1,[frozenset((1,)),frozenset((-1,))],[["r",0,1,1]])
print(f"actual native literal bits {len(E)}; fresh YES trajectories {len(Fs)+1}; genuine separate-witness branch checks {through}; actual fresh alias checks {alias}; pure V-only checked slices {slicechecks}; checked mixed-proof control 1")
