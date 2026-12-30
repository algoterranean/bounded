"""Replay from supplied target full rows, independent physical local-row checks."""
from virtual_wrapper import *
def snap(M):
    return M.t,M.s,M.h,tuple(M.head),tuple(tuple(sorted((i,x) for i,x in z.items() if x)) for z in M.tapes)
def check_step(pre,rr,F,q):
    t,s,h,H,T=pre;ac=rr.actions
    assert s<q
    hs=tuple(max(0,H[j]+ac[6+j]-1) for j in range(5))
    nh=min(len(F)+1,max(0,h+ac[5]-1));ts=[]
    for j in range(5):
        z=dict(T[j]);z[H[j]]=ac[j];ts.append(tuple(sorted((i,x) for i,x in z.items() if x)))
    return t+1,rr.dest,nh,hs,tuple(ts)
def read_row(C,M,F):
    return C.literal_row(M.s,N.read_input(F,M.h),tuple(z.get(h,0) for z,h in zip(M.tapes,M.head)))
def target_history(E,q,rows,F):
    T=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);record=[snap(T)]
    while T.s<q:
        rr=rows[N.scan_index(T.s,N.read_input(F,T.h),tuple(z.get(h,0) for z,h in zip(T.tapes,T.head)))]
        expect=check_step(record[-1],rr,F,q);T.step();assert snap(T)==expect;record.append(expect)
        assert T.t<100
    return record
def replay(C,F,target,q):
    t=len(target)-1;limit=128*(len(F)+len(SUFFIX)+2+(t+2)**2)
    M=N.Machine(F,5,C.q,C.literal_row);rec=[snap(M)];j=0
    checks=0
    while M.s<C.q:
        st=C.states[M.s]
        if st[0]=='read1':
            assert virtual(M,st[1])==target[j][1:];j+=1
        rr=read_row(C,M,F);expect=check_step(rec[-1],rr,F,C.q)
        M.step();assert snap(M)==expect;rec.append(expect);checks+=1
        assert M.t<limit
    assert virtual(M,q if M.s==C.q else q+1)==target[-1][1:] and j==t
    assert len(rec)==M.t+1 and all(r[1]<C.q for r in rec[:-1]) and rec[-1][1]>=C.q
    return rec,checks
# One-step terminal YES uses actual literal row and separate Val witness in old Q.
q=1;rows=tuple(N.Row(q,(1,2,1,2,1,2,2,0,2,0,2)) for _ in range(972))
E=N.serialize(rows,q,5);C=Compiler(E);wire=C.compile()
# Complete pinned parser must accept this physically serialized table.
assert N.parse(wire,5) is not None
F=N.encode_formula((((0,1),),));K=F+SUFFIX;old=target_history(E,q,rows,K)
assert N.raw_verify(F,(1,)) and N.raw_verify(K,(1,)) and old[-1][1]==q
new,k=replay(C,F,old,q)
assert new[-1][1]==C.q
# All literal marker fields paid by actual shape. Fixed suffix degree envelope.
c=(len(SUFFIX)+1).bit_length();d=1;dp=2*c*d+11
assert len(old)-1<=(len(K)+2)**d and len(new)-1<=(len(F)+2)**dp
# A concrete forged predecessor/local row must fail independent checker.
bad=list(new);row=list(bad[1]);row[2]+=1;bad[1]=tuple(row)
M=N.Machine(F,5,C.q,C.literal_row);assert check_step(bad[0],read_row(C,M,F),F,C.q)!=bad[1]
print('full physical replay states',C.q,'literal serialized bits',len(wire),'target full rows',len(old),'retained wrapper full rows',len(new),'independent row checks',k,'forged row rejected; actual YES witness transport and raw clock checked')
