"""Direct source adapter for certified sentinel/unary scratch programs.
Actual sparse_source work tapes use origin sentinel, terminal contiguous tallies.
Wire-level composition with D1994 target backend and old Q checker."""
from sparse_source import *
from pipeline import Pipeline,SCANS,YES,NO,mvstate,virtual,snap_target,src_snap
class TallyPipeline(Pipeline):
    def __init__(self,P,E):super().__init__(P,E);self.initial=('dleft1',)
    def row(self,st,a,w):
        tag,*v=st;wr=list(w);ms=[1]*5
        def ret(nxt,write=(),move=(),inputmove=1):
            for j,x in write:wr[j]=x
            for j,x in move:ms[j]=x
            return nxt,tuple(wr)+(inputmove,)+tuple(ms)
        if tag=='dleft1':return ret(('dleft2',),((0,2),),((0,2),))
        if tag=='dleft2':return ret(('direct',0),((0,1),),((0,2),))
        if tag=='direct':
            s=v[0];r=self.srows[N.scan_index(s,a,(w[1],w[2]))];ac=r.actions
            nxt=YES if r.dest==self.sq else NO if r.dest==self.sq+1 else ('direct',r.dest)
            nxt=('finish1',) if nxt==YES else nxt
            W=((1,ac[0]),(2,ac[1]));M=((1,ac[3]),(2,ac[4]))
            if ac[5]:return ret(('dout',ac[5],nxt),W+((0,1),),M+((0,2),),ac[2])
            return ret(nxt,W,M,ac[2])
        if tag=='dout':return ret(v[1],((0,v[0]),),((0,2),))
        if tag=='finish1':return ret(('finish2',),((0,2),),((0,2),))
        if tag=='finish2':return ret(mvstate(0,3,0,('direw',)),((0,2),))
        if tag=='direw':
            if w[0]==2:return ret(('drew',1))
            return ret(mvstate(0,2,0,st)) if w[0]==1 else ret(NO)
        if tag=='drew':
            j=v[0]
            return ret(('derase',j),move=((j,2),)) if w[j]==2 else ret(st,move=((j,0),))
        if tag=='derase':
            j=v[0]
            if w[j]==1:return ret(st,write=((j,0),),move=((j,2),))
            if w[j]==0:return ret(('drewblank',j))
            return ret(NO)
        if tag=='drewblank':
            j=v[0]
            if w[j]==2:return ret(('drew',2) if j==1 else ('init',0),write=((j,0),))
            return ret(st,move=((j,0),))
        return super().row(st,a,w)
    def compile(self):
        states=[self.initial];idx={self.initial:0}
        dep={'read1':(0,), 'read2':(0,), 'gh':(1,2,3,4),'gs0':(1,),'gf0':(1,),'gs1':(1,),'gf1':(1,), 'rew':(1,), 'seek':(1,), 'flag':(1,), 'markdest':(1,), 'direct':(-1,1,2), 'direw':(0,)}
        for st in states:
            ds=(st[1],) if st[0] in ('drew','derase','drewblank') else dep.get(st[0],())
            for vals in itertools.product(*(range(4) if j==-1 else range(3) for j in ds)):
                a=0;ww=[0]*5
                for j,x in zip(ds,vals):
                    if j==-1:a=x
                    else:ww[j]=x
                d,_=self.row(st,a,ww)
                if d not in (YES,NO) and d not in idx:idx[d]=len(states);states.append(d)
        q=len(states);print('tally direct pipeline states',q,flush=True);wq=N.width(q);out=bytearray(b'\x01')*q+bytearray(b'\x00')
        for st in states:
            for a,w in SCANS:
                dst,acts=self.row(st,a,w);z=q if dst==YES else q+1 if dst==NO else idx[dst]
                out.extend(N.bits(z,wq))
                for x in acts:out.extend(N.bits(x,2))
        out.append(1);self.states=states;self.idx=idx;self.q=q;self.E=out;return out

def run_replay(C,F,ph,th,q):
    from virtual_wrapper import packed
    sys.path.insert(0,str(here.parents[1]/'C2001_C2008/G2004'))
    import packed_q as Q
    M=N.Machine(F,5,C.q,C.literal_row);rec=[Q.snap(M)];pc=[];tc=[];cut=None
    while M.s<C.q:
        st=C.states[M.s]
        if st[0] in ('direct','finish1'):
            out=tuple(M.tapes[0].get(i+1,0)-1 for i in range(2,M.head[0],2))
            ts=tuple(tuple(sorted((i,x) for i,x in z.items() if x)) for z in M.tapes[1:3])
            pc.append((C.sq if st[0]=='finish1' else st[1],M.h,tuple(M.head[1:3]),ts,out))
        if st[0]=='read1':
            if cut is None:
                cut=M.t;H,L=packed(M);assert H==[0,0] and L==[{},{}] and all(not any(z.values()) for z in M.tapes[2:])
            tc.append(virtual(M,st[1]))
        rr=C.literal_row(M.s,N.read_input(F,M.h),tuple(z.get(h,0) for z,h in zip(M.tapes,M.head)))
        ex=Q.step(rec[-1],rr,F);M.step();ss=Q.snap(M);assert ss==ex;rec.append(ss)
        assert M.t<128*(len(F)+2+len(ph)**2+len(th)**2)
    tc.append(virtual(M,q if M.s==C.q else q+1));assert tc==th and pc==ph
    return rec,cut
if __name__=='__main__':
    P,pq,_=compile_source(('start',),sparse_step)
    q=1;rows=tuple(N.Row(q,(1,2,1,2,1,2,2,0,2,0,2)) for _ in range(972));E=N.serialize(rows,q,5)
    C=TallyPipeline(P,E);wire=C.compile();assert N.parse(wire,5) is not None
    F=N.encode_formula((((0,1),),));K,ph=source_run(P,F);D,_=spec((((0,1),),));assert rawparse(K)==D
    T=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);th=[snap_target(T)];T.step();th.append(snap_target(T))
    rec,cut=run_replay(C,F,ph,th,q)
    import packed_q as Q
    v=forward((((0,1),),),(1,));assert N.raw_verify(K,v)
    old=Q.build(E,K,[(i,*z) for i,z in enumerate(th)],1,v)
    assert Q.check_q(E,Q.mark(K),Q.mark((1,)),Q.mark(()),old)
    # explicit source degree a=4 suffices for constructed stage; conservative composite degree.
    aa=4;assert len(ph)-1<=(len(F)+2)**aa;dp=2*(aa+2)*2+12
    new=Q.build(wire,F,rec,dp,(1,));assert Q.check_q(wire,Q.mark(F),Q.mark((1,)*dp),Q.mark(()),new)
    print('literal bits',len(wire),'P source steps',len(ph)-1,'physical wrapper steps',len(rec)-1,'phase cutoff',cut,'target steps',len(th)-1,'packed target',len(old.trace),'packed wrapper',len(new.trace),'clock',len(new.clock),'degree',dp,'both old Q passed')
