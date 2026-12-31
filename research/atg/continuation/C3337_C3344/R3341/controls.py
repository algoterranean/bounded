from watchdog import *
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
def clean(mem):return all(not any(t.values()) for t in mem.tapes)
def run(W,F):
    n=len(F);cap=(n+2)**W.h;pre,t=time_formula(n,W.h)
    M=N.Machine(F,5,W.q,W.row)
    M.run(pre)
    assert W.states[M.s]==('sim',0),(n,W.h,pre,W.states[M.s],M.t)
    assert M.h==0 and M.head==[0,0,0,0,1]
    assert all(not any(m.values())for m in M.tapes[:4])
    assert M.tapes[4].get(0)==2 and M.tapes[4].get(cap+1)==2
    assert all(M.tapes[4].get(j)==1 for j in range(1,cap+1))
    # direct independent finite table semantics (also supports virtual 4-active
    # source table, with no claim such a table is itself historical 4-tape code).
    K=W.active;head=[0]*K;mem=[{} for _ in range(K)];inp=0;st=0
    for _ in range(cap):
        if st>=W.sq:break
        a=N.read_input(F,inp);w=tuple(mem[j].get(head[j],0) for j in range(K))
        rr=W.src[N.scan_index(st,a,w)];x=rr.actions
        for j in range(K):
            mem[j][head[j]]=x[j];head[j]=max(0,head[j]+x[K+1+j]-1)
        inp=min(len(F)+1,max(0,inp+x[K]-1));st=rr.dest
    want=st==W.sq
    M.run(t+1)
    assert M.t==t and M.s==(W.q if want else W.q+1),(M.t,t,M.s,want)
    assert M.h==0 and M.head==[0]*5 and clean(M)
    return t,want
checks=0
for h in (1,2,3):
    W=Wrapper(h,source())
    E=W.literal();assert N.parse(E,5)[0]==W.q
    print('actual blank-init timed wrapper h',h,'states',W.q,'bits',len(E),'sha',W.digest,flush=True)
    for n in range(5):
        times=[]
        for F in list(product((0,1),repeat=n)):
            t,yes=run(W,F);times.append(t);checks+=1
        assert len(set(times))==1
    # actual SAT unit input first bit0 => fixture source YES. Full real Q.
    if h==1:
        F=tuple(N.encode_formula([[(0,True)]]));pre,t=time_formula(len(F),h)
        M=N.Machine(F,5,W.q,W.row);hist=[Q.snap(M)]
        while M.s<W.q:M.step();hist.append(Q.snap(M))
        assert M.t==t and M.s==W.q and clean(M)
        rec=Q.build(E,F,hist,2,(True,))
        assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(()),rec,N.parse(E,5))
        print('actual full positive Q raw/time/trace/clock',len(F),t,len(rec.trace),len(rec.clock),flush=True)
print('blank-init exact time/sign/cap/scrub native controls',checks)

# Actual false-NO on same witnessed positive raw: timeout flag cannot be trusted
# as SAT NO when supplied true challenge (this is a deliberately unsound source).
W=Wrapper(1,source(True));E=W.literal();p=N.parse(E,5)
F=tuple(N.encode_formula([[(0,True)]]));M=N.Machine(F,5,W.q,W.row);hist=[Q.snap(M)]
while M.s<W.q:M.step();hist.append(Q.snap(M))
assert M.t==time_formula(len(F),1)[1] and M.s==W.q+1 and clean(M)
rec=Q.build(E,F,hist,2,())
assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(()),rec,p)
assert not Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark((1,)),rec,p)
print('actual cleaned false NO same raw/time; Q invalid challenge pass true challenge fail',len(F),M.t)
W=Wrapper(2,source4(),4)
E=W.literal();assert N.parse(E,5)[0]==W.q
c=0
for n in range(4):
    for F in product((0,1),repeat=n):run(W,F);c+=1
print('generic four-active finite table wrapped in actual five-native code',W.q,len(E),W.digest,'controls',c)
