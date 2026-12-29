"""Full physical row sink of composite replay, independent local checks."""
from pipeline import *
P,_,_=compile_source(('busy',),busy_step)
E,q,rows=target();C=Pipeline(P,E);wire=C.compile();assert N.parse(wire,5) is not None
F=();K,ph=source_run(P,F);T=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);hist=[snap_target(T)]
while T.s<q:T.step();hist.append(snap_target(T))
rec=[];stats=replay(C,F,K,ph,hist,q,sink=rec.append)
assert len(rec)==stats[2]+1 and rec[-1][1]==C.q
for pre,nxt in zip(rec,rec[1:]):
    t,s,h,H,T=pre;ww=tuple(dict(z).get(i,0) for z,i in zip(T,H));r=C.literal_row(s,N.read_input(F,h),ww);a=r.actions
    ts=[]
    for j in range(5):
        z=dict(T[j]);z[H[j]]=a[j];ts.append(tuple(sorted((i,x) for i,x in z.items() if x)))
    expected=(t+1,r.dest,min(len(F)+1,max(0,h+a[5]-1)),tuple(max(0,H[j]+a[6+j]-1) for j in range(5)),tuple(ts))
    assert nxt==expected
assert all(x[1]<C.q for x in rec[:-1])
print('full composite physical rows',len(rec),'independent local transitions',len(rec)-1,'P and target exact histories',len(ph),len(hist),'early elapsed',stats[2])
# Cross-role actual old Q packed trace/clock/Val checker on BOTH physical runs.
sys.path.insert(0,str(here.parent/'G2004'))
import packed_q as Q
# Target hist lacks explicit step ordinal; restore it from supplied chronological rows.
target_rows=[(i,*z) for i,z in enumerate(hist)]
old=Q.build(E,K,target_rows,1,())
assert Q.check_q(E,Q.mark(K),Q.mark((1,)),Q.mark(()),old)
# Fixed source a=1 for this actual fixture, target d=1, D=(a+2)(d+1).
dp=2*(1+2)*(1+1)+12
new=Q.build(wire,F,rec,dp,())
# Old Q checks literal original F, actual separate genuine empty marked witness.
assert Q.check_q(wire,Q.mark(F),Q.mark((1,)*dp),Q.mark(()),new)
print('cross-role exact old Q: target packed trace',len(old.trace),'wrapper packed trace',len(new.trace),'wrapper capped clock',len(new.clock),'paid unary degree',dp)
