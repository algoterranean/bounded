"""Actual five-to-five normalizer/target wrapper: literal canonical
five-tape table is permuted and output written as old paired virtual
input, scratch tapes cleared, D1994 backend resumes at actual init."""
from canonical import *
sys.path.insert(0,str(base/'C1993_C2000/D1994'))
from virtual_wrapper import Compiler,virtual,snap_target,mvstate,build_target

class CanonPipeline(Compiler):
    def __init__(self,P,pq,E):
        super().__init__(E);self.P=P;self.pq=pq
        self.pre=decode_native(P,pq);self.initial=('can_left1',)
    def row(self,st,a,w):
        tag,*v=st;wr=list(w);mv=[1]*5
        def ret(d,write=(),moves=(),im=1):
            for j,x in write:wr[j]=x
            for j,x in moves:mv[j]=x
            return d,tuple(wr)+(im,*mv)
        if tag=='can_left1':return ret(('can_left2',),((0,2),),((0,2),))
        if tag=='can_left2':return ret(('can_pre',0),((0,1),),((0,2),))
        if tag=='can_pre':
            s=v[0]
            # physical T1..4 = old canonical T0..3; physical T0 = old
            # output T4, expanded into paired bit encoding.
            rr=self.pre(s,a,tuple(w[1:])+ (w[0],));ac=rr.actions
            nxt=NO if rr.dest==self.pq+1 else ('can_seal1',) if rr.dest==self.pq else ('can_pre',rr.dest)
            write=tuple((j+1,ac[j]) for j in range(4));moves=tuple((j+1,ac[6+j]) for j in range(4))
            if ac[10]==2:
                assert ac[4] in (1,2)
                return ret(('can_out2',ac[4],nxt),write+((0,1),),moves+((0,2),),ac[5])
            assert ac[10]==1
            return ret(nxt,write,moves,ac[5])
        if tag=='can_out2':return ret(v[1],((0,v[0]),),((0,2),))
        if tag=='can_seal1':return ret(('can_seal2',),((0,2),),((0,2),))
        if tag=='can_seal2':return ret(mvstate(0,3,0,('can_irew',)),((0,2),))
        if tag=='can_irew':
            if w[0]==2:return ret(('can_clear_r',1))
            return ret(mvstate(0,2,0,st)) if w[0]==1 else ret(NO)
        # Every canonical success has all scratch heads inside paid
        # region or at its right marker, never at its left origin marker.
        # Therefore first 2 on moving right is genuine right sentinel.
        if tag=='can_clear_r':
            j=v[0]
            if w[j]==2:return ret(('can_clear_l',j),((j,0),),((j,0),))
            return ret(st,moves=((j,2),))
        if tag=='can_clear_l':
            j=v[0]
            if w[j]==2:return ret(('can_clear_r',j+1) if j<4 else ('init',0),((j,0),))
            return ret(st,((j,0),),((j,0),))
        return super().row(st,a,w)
    def compile(self):
        states=[self.initial];idx={self.initial:0}
        # All scans, actual complete finite-state closure and rows.
        for st in states:
            for a,w in SCANS:
                d,_=self.row(st,a,w)
                if d not in (YES,NO) and d not in idx:idx[d]=len(states);states.append(d)
        q=len(states);self.q=q;self.states=states;self.idx=idx;W=N.width(q)
        out=bytearray(b'\1')*q+bytearray(b'\0')
        for st in states:
            for a,w in SCANS:
                d,ac=self.row(st,a,w);z=q if d==YES else q+1 if d==NO else idx[d]
                out.extend(N.bits(z,W))
                for x in ac:out.extend(N.bits(x,2))
        out.append(1);self.E=out
        assert len(out)==q+2+q*972*(W+22)
        return out

def replay_wrapper(C,F,K,q,rows,keep=False):
    T=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    old=[snap_target(T)]
    while T.s<q:
        T.step();old.append(snap_target(T));assert T.t<5000
    M=N.Machine(F,5,C.q,C.literal_row)
    target=[];cut=None
    if keep:
        sys.path.insert(0,str(base/'C2001_C2008/G2004'))
        import packed_q as Q
        hist=[Q.snap(M)]
    else:hist=None
    while M.s<C.q:
        st=C.states[M.s]
        if st[0]=='read1':
            if cut is None:
                cut=M.t
                # Exact actual paired K with left and right wall markers.
                t=M.tapes[0]
                assert tuple(t.get(j,0) for j in range(2*len(K)+4))==(2,1)+tuple(x for b in K for x in (1,1+b))+(2,2)
                assert all(not x for j,x in t.items() if j>=2*len(K)+4)
                assert M.head[0]==0
            target.append(virtual(M,st[1]))
        if keep:
            rr=C.literal_row(M.s,N.read_input(F,M.h),tuple(z.get(h,0) for z,h in zip(M.tapes,M.head)))
            expected=Q.step(hist[-1],rr,F)
        M.step()
        if keep:
            actual=Q.snap(M);assert actual==expected;hist.append(actual)
        assert M.t<=2000*(len(F)+len(K)+T.t+2)**3
    target.append(virtual(M,q if M.s==C.q else q+1))
    assert target==old and cut is not None
    return T.t,M.t,cut,hist,old
