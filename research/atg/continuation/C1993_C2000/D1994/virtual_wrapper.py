"""Actual five-tape literal wrapper backend. No host interpreter in emitted run.
Physical prefix F -> F plus fixed tautological raw clause; virtual input and
two packed tapes, three direct tapes. Full target native rows are compiled."""
from pathlib import Path
import importlib.util,sys,itertools,collections,random,time
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1201/native_wrapper1130.py'
sp=importlib.util.spec_from_file_location('native_wrapper1130',p);N=importlib.util.module_from_spec(sp);sys.modules[sp.name]=N;sp.loader.exec_module(N)
YES='YES';NO='NO';SCANS=tuple(itertools.product(range(4),itertools.product(range(3),repeat=5)))
# itertools.product eagerly materializes both lists, exactly actual table scan order.
SUFFIX=N.encode_formula((((0,1),(0,0)),))
def mvstate(tape,n,sg,nxt):return nxt if n==0 else ('mv',tape,n,sg,nxt)
def pair(a):return ((2,1),(1,1),(1,2),(2,2))[a]
def unpair(x,y):return {(2,1):0,(1,1):1,(1,2):2,(2,2):3}.get((x,y))
class Compiler:
    def __init__(self,E):
        parsed=N.parse(E,5);assert parsed is not None
        self.eq,self.erows=parsed
        self.initial=('left1',)
    def row(self,st,a,w):
        tag,*v=st;wr=list(w);ms=[1]*5;im=1
        def ret(nxt,write=None,move=None,inputmove=1):
            if write:
                for j,x in write:wr[j]=x
            if move:
                for j,x in move:ms[j]=x
            return nxt,tuple(wr)+(inputmove,)+tuple(ms)
        if tag=='mv':
            j,n,sg,nxt=v
            return ret(mvstate(j,n-1,sg,nxt),move=((j,sg),))
        if tag=='left1':return ret(('left2',),((0,2),),((0,2),))
        if tag=='left2':return ret(('copy',),((0,1),),((0,2),),2)
        if tag=='copy':
            if a in (1,2):return ret(('copy2',a),((0,1),),((0,2),))
            if a==3:return ret(('suf1',0))
            return ret(NO)
        if tag=='copy2':return ret(('copy',),((0,v[0]),),((0,2),),2)
        if tag=='suf1':
            i=v[0]
            if i==len(SUFFIX):return ret(('right1',))
            return ret(('suf2',i),((0,1),),((0,2),))
        if tag=='suf2':
            i=v[0];return ret(('suf1',i+1),((0,1+SUFFIX[i]),),((0,2),))
        if tag=='right1':return ret(('right2',),((0,2),),((0,2),))
        if tag=='right2':return ret(mvstate(0,3,0,('irew',)),((0,2),))
        if tag=='irew':
            if w[0]==2:return ret(('init',0))
            return ret(mvstate(0,2,0,st)) if w[0]==1 else ret(NO)
        if tag=='init':
            i=v[0];val=(2,0,2,0,2)[i]
            return ret(('init',i+1),((1,val),),((1,2),)) if i<4 else ret(mvstate(1,4,0,('read1',0)),((1,val),))
        if tag=='read1':
            s=v[0]
            return ret(('read2',s,w[0]),move=((0,2),)) if w[0] else ret(NO)
        if tag=='read2':
            s,first=v;aa=unpair(first,w[0])
            return ret(('gh',s,aa,-1,-1),move=((0,0),)) if aa is not None else ret(NO)
        # gather virtual symbols scanning packed blocks; state finite.
        if tag=='gh':
            s,aa,x,y=v
            if w[1] in (1,2):return ret(('gs0',s,aa,x,y),move=((1,2),))
            if x<0 or y<0:return ret(NO)
            rr=self.erows[N.scan_index(s,aa,(x,y,w[2],w[3],w[4]))];ac=rr.actions
            imv=ac[5]
            if (aa==0 and imv==0) or (aa==3 and imv==2):imv=1
            data=(rr.dest,ac[0],ac[1],ac[6],ac[7])
            return ret(('append',1,imv,data),((1,1),(2,ac[2]),(3,ac[3]),(4,ac[4])),((1,2),(0,imv),(2,ac[8]),(3,ac[9]),(4,ac[10])))
        if tag=='gs0':
            s,aa,x,y=v;return ret(('gf0',s,aa,x,y,w[1]),move=((1,2),))
        if tag=='gf0':
            s,aa,x,y,u=v
            if w[1]==2:
                if x!=-1:return ret(NO)
                x=u
            elif w[1]!=1:return ret(NO)
            return ret(('gs1',s,aa,x,y),move=((1,2),))
        if tag=='gs1':
            s,aa,x,y=v;return ret(('gf1',s,aa,x,y,w[1]),move=((1,2),))
        if tag=='gf1':
            s,aa,x,y,u=v
            if w[1]==2:
                if y!=-1:return ret(NO)
                y=u
            elif w[1]!=1:return ret(NO)
            return ret(('gh',s,aa,x,y),move=((1,2),))
        if tag=='append':
            i,imv,data=v;val=(1,0,1,0,1)[i]
            extra=((0,imv),) if i==1 else ()
            if i<4:return ret(('append',i+1,1,data),((1,val),),((1,2),)+extra)
            return ret(mvstate(1,4,0,('rew',('seek',data,0))),((1,val),))
        if tag=='rew':
            nxt=v[0]
            if w[1]==2:return ret(nxt)
            return ret(mvstate(1,5,0,st)) if w[1]==1 else ret(NO)
        if tag=='seek':
            data,j=v;off=2+2*j
            if w[1] not in (1,2):return ret(NO)
            return ret(mvstate(1,off,2,('flag',data,j,w[1]==2)))
        if tag=='flag':
            data,j,orig=v;off=2+2*j
            if w[1]==1:return ret(mvstate(1,5-off,2,('seek',data,j)))
            if w[1]!=2:return ret(NO)
            return ret(('write',data,j,orig),move=((1,0),))
        if tag=='write':
            data,j,orig=v
            return ret(('moveflag',data,j,orig),((1,data[1+j]),),((1,2),))
        if tag=='moveflag':
            data,j,orig=v;off=2+2*j;d=data[3+j]
            nxt=('seek',data,1) if j==0 else (YES if data[0]==self.eq else NO if data[0]==self.eq+1 else ('read1',data[0]))
            rew=('rew',nxt)
            if d==1 or (d==0 and orig):return ret(mvstate(1,off,0,rew),((1,2),))
            return ret(mvstate(1,5,d,('markdest',j,rew)),((1,1),))
        if tag=='markdest':
            j,rew=v
            if w[1]!=1:return ret(NO)
            return ret(mvstate(1,2+2*j,0,rew),((1,2),))
        raise AssertionError(st)
    def compile(self):
        # symbolic finite-control closure. Cache destination possibilities by
        # the precise read fields (all write-preserve trits filled per row).
        states=[self.initial];idx={self.initial:0}
        for st in states:
            dep={'copy':(-1,), 'irew':(0,), 'read1':(0,), 'read2':(0,),
                 'gh':(1,2,3,4),'gs0':(1,),'gf0':(1,),'gs1':(1,),'gf1':(1,),
                 'rew':(1,), 'seek':(1,), 'flag':(1,), 'markdest':(1,)}.get(st[0],())
            for vals in itertools.product(*(range(4) if j==-1 else range(3) for j in dep)):
                a=0;ww=[0]*5
                for j,x in zip(dep,vals):
                    if j==-1:a=x
                    else:ww[j]=x
                dst,_=self.row(st,a,ww)
                if dst not in (YES,NO) and dst not in idx:idx[dst]=len(states);states.append(dst)
        q=len(states);print('symbolic states',q,flush=True);wq=N.width(q);out=bytearray(b'\x01')*q+bytearray(b'\x00')
        for st in states:
            for a,w in SCANS:
                dst,acts=self.row(st,a,w)
                z=q if dst==YES else q+1 if dst==NO else idx[dst]
                out.extend(N.bits(z,wq))
                for x in acts:out.extend(N.bits(x,2))
        out.append(1)
        self.states=states;self.idx=idx;self.q=q;self.E=out
        assert len(out)==q+2+q*972*(wq+22)
        return out
    def literal_row(self,s,a,w):
        q=self.q;ww=N.width(q);R=ww+22;i=q+1+N.scan_index(s,a,w)*R
        b=self.E[i:i+R]
        val=lambda bits:sum(x<<(len(bits)-1-j) for j,x in enumerate(bits))
        return N.Row(val(b[:ww]),tuple(val(b[ww+2*j:ww+2*j+2]) for j in range(11)))
def packed(M):
    D=M.tapes[1];cs=[];j=0
    while D.get(5*j,0)!=0:
        assert D.get(5*j,0)==(2 if j==0 else 1)
        cs.append(tuple(D.get(5*j+i,0) for i in range(1,5)));j+=1
    H=[];T=[]
    for k in (0,1):
        heads=[j for j,c in enumerate(cs) if c[2*k+1]==2]
        assert len(heads)==1
        H.append(heads[0]);T.append({j:c[2*k] for j,c in enumerate(cs) if c[2*k]})
    return H,T
def virtual(M,vs):
    h=M.head[0]//2;H,T=packed(M)
    return vs,h,tuple(H+M.head[2:]),tuple(tuple(sorted(d.items())) for d in T+[{i:x for i,x in a.items() if x} for a in M.tapes[2:]])
def snap_target(M):
    return M.s,M.h,tuple(M.head),tuple(tuple(sorted((i,x) for i,x in d.items() if x)) for d in M.tapes)
def build_target(kind):
    q=5 if kind==0 else 2 if kind==1 else 1;rows=[]
    for s in range(q):
        for a,w in SCANS:
            # kind0: repeated moves with origin clamp, nonzero symbols, right
            # wall on long transformed input read by looping. kind1: input-
            # dependent short loop reaching actual right wall.
            if kind==0:
                d=s+1 if s+1<q else q
                act=tuple(((j+s)%3 if s!=3 else w[j]) for j in range(5))+(0 if s==0 else 2,)+tuple((0 if s==0 or (s==3 and j%2==0) else 2 if s in(1,2) else 1) for j in range(5))
            elif kind==1:
                if s==0:
                    d=1;act=(1,0,2,1,2,2,2,2,2,2,2)
                else:
                    d=q+1 if a==3 else 1
                    act=(2,1,1,2,1,2,2,0,2,0,2)
            else:
                d=q+1 if a==3 else 0
                m0=0 if a in(0,2) else 2
                m1=0 if a==0 else 2
                act=(1,2,1,2,1,2,m0,m1,2,0,2)
            rows.append(N.Row(d,act))
    E=N.serialize(rows,q,5);return E,q,tuple(rows)
def exercise(C,F,rows,q):
    K=F+SUFFIX;T=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    old=[snap_target(T)]
    while T.s<q and T.t<200: T.step();old.append(snap_target(T))
    assert T.s>=q
    M=N.Machine(F,5,C.q,C.literal_row)
    checkpoints=[];total=0
    while M.s<C.q:
        st=C.states[M.s]
        if st[0]=='read1':checkpoints.append(virtual(M,st[1]))
        M.step();total+=1
        assert total<200000
    terminal=q if M.s==C.q else q+1
    checkpoints.append(virtual(M,terminal))
    assert checkpoints==old,(checkpoints[:1],old[:1],len(checkpoints),len(old))
    assert total<40*(len(F)+len(SUFFIX)+2+(T.t+2)**2)
    return T.t,total,len(checkpoints)
if __name__=='__main__':
    # small literal fixture retains all five virtual work tapes and actual wall scan.
    totals=[0,0,0,0]
    for kind in (tuple(map(int,sys.argv[1:])) if len(sys.argv)>1 else (0,1,2)):
        E,q,rows=build_target(kind);C=Compiler(E);out=C.compile()
        # Actual canonical native parser checks complete literal row table.
        parsed=N.parse(out,5)
        assert parsed is not None and parsed[0]==C.q
        for s in range(C.q):
            for a,w in (SCANS[0],SCANS[-1]):
                assert parsed[1][N.scan_index(s,a,w)]==C.literal_row(s,a,w)
        del parsed
        print('literal compiler target',kind,'states',C.q,'bytes-as-bits',len(out),flush=True)
        for F in ((),N.encode_formula((((0,1),),)),N.encode_formula((((0,1),(1,0)),((1,1),)))):
            t,m,k=exercise(C,F,rows,q)
            totals[0]+=1;totals[1]+=t;totals[2]+=m;totals[3]+=k
        del C,out
    print('actual serialized runs, target steps, wrapper physical steps, exact virtual checkpoints:',totals,flush=True)
