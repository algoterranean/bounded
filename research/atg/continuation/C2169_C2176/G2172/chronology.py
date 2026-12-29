"""Independent literal D1994 state path and exact native macro count.
No host interpreter emits the target path: independently derive schedule
from supplied old represented configurations, compare every physical step."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2161_C2168/G2164'))
from macro_control import *

def mvseq(j,n,d,nxt):
    return [('mv',j,k,d,nxt) for k in range(n,0,-1)]
def rewseq(i,nxt):
    r=('rew',nxt); result=[]
    for _ in range(i):result += [r]+mvseq(1,5,0,r)
    return result+[r]
def seekseq(h,d,data,j,q):
    off=2+2*j; seek=('seek',data,j);result=[]
    for i in range(h):
        flag=('flag',data,j,i==0)
        result += [seek]+mvseq(1,off,2,flag)+[flag]+mvseq(1,5-off,2,seek)
    flag=('flag',data,j,h==0)
    result += [seek]+mvseq(1,off,2,flag)+[flag,('write',data,j,h==0),('moveflag',data,j,h==0)]
    nxt=('seek',data,1) if j==0 else ('YES' if data[0]==q else 'NO' if data[0]==q+1 else ('read1',data[0]))
    r=('rew',nxt)
    hn=max(0,h+d-1)
    if hn!=h:
        mark=('markdest',j,r)
        result+=mvseq(1,5,d,mark)+[mark]
    result+=mvseq(1,off,0,r)+rewseq(hn,nxt)
    assert len(result)==7*h+2*off+5+6*hn+(6 if hn!=h else 0)
    return result

def macro(z,L,K,row,q):
    s,ih,H,C=z; aa=N.read_input(K,ih); ac=row.actions
    x=y=-1
    syms=[dict(C[t]).get(H[t],0) for t in range(5)]
    seq=[('read1',s),('read2',s,((2,1),(1,1),(1,2),(2,2))[aa][0])]
    for i in range(L):
        oldx,oldy=x,y
        u0=dict(C[0]).get(i,0);u1=dict(C[1]).get(i,0)
        if i==H[0]:x=u0
        if i==H[1]:y=u1
        seq += [('gh',s,aa,oldx,oldy),('gs0',s,aa,oldx,oldy),('gf0',s,aa,oldx,oldy,u0),
                ('gs1',s,aa,x,oldy),('gf1',s,aa,x,oldy,u1)]
    assert (x,y)==tuple(syms[:2])
    seq += [('gh',s,aa,x,y)]
    im=1 if (aa==0 and ac[5]==0) or (aa==3 and ac[5]==2) else ac[5]
    data=(row.dest,ac[0],ac[1],ac[6],ac[7])
    seq += [('append',i,im if i==1 else 1,data) for i in range(1,5)]
    r=('rew',('seek',data,0))
    seq += mvseq(1,4,0,r)+rewseq(L,('seek',data,0))
    assert len(seq)==12+11*L
    seq += seekseq(H[0],ac[6],data,0,q)+seekseq(H[1],ac[7],data,1,q)
    assert len(seq)<=60*(L+2)
    return seq

def check(F,K,C,old):
    M=N.Machine(F,5,C.q,C.literal_row)
    while M.s<C.q and C.states[M.s][0]!='read1':M.step()
    cut=M.t;steps=[];rows_checked=0
    for i,z in enumerate(old[:-1]):
        assert_pack(M,z,i+1)
        a=N.read_input(K,z[1]);s=z[0];H=z[2];V=z[3]
        oldrow=C.erows[N.scan_index(s,a,tuple(dict(V[t]).get(H[t],0) for t in range(5)))]
        seq=macro(z,i+1,K,oldrow,C.eq)
        prev=M.t
        for st in seq:
            assert C.states[M.s]==st,(st,C.states[M.s],M.t)
            w=tuple(a.get(h,0) for a,h in zip(M.tapes,M.head))
            r=C.literal_row(M.s,N.read_input(F,M.h),w)
            # No native source interpreter; row decoded from literal bytes.
            # Read-only phase actions exactly preserve all cells and host input.
            if st[0] in ('rew','seek','flag','mv'):
                wr=w;ms=[1]*5
                if st[0]=='mv':ms[st[1]]=st[3]
                if st[0]=='flag' and w[1]==2:ms[1]=0
                assert r.actions==wr+(1,)+tuple(ms)
                rows_checked+=1
            M.step()
        assert M.t-prev==len(seq)
        assert_pack(M,old[i+1],i+2)
        steps.append(len(seq))
    assert M.s==(C.q if old[-1][0]==C.eq else C.q+1)
    return cut,steps,rows_checked

if __name__=='__main__':
    P,pq=compile_actual();E,q,rows=target();C=CanonPipeline(P,pq,E);wire=C.compile();C._targetE=E
    print('literal wrapper',C.q,len(wire),hashlib.sha256(wire).hexdigest(),flush=True)
    for Cn in ((),(((0,1),),),(((0,1),(0,0)),)):
        F=N.encode_formula(Cn);K,names=spec(Cn)
        T=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);hist=[Q.snap(T)]
        while T.s<q:T.step();hist.append(Q.snap(T))
        v=tuple(1 for _ in range(len(names)));assert N.raw_verify(K,v)
        old=Q.build(E,K,hist,2,v)
        assert Q.check_q(E,Q.mark(K),Q.mark((1,)*2),bytearray(),old)
        decoded=decode_trace(E,K,old)
        cut,steps,checked=check(F,K,C,decoded)
        print('actual F/K',len(F),len(K),'cut',cut,'exact complete state chronology',steps,'literal scan/mv rows checked',checked,flush=True)
