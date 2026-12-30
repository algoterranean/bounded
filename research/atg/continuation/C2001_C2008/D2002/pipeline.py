"""Actual source-transducer→five-work-tape native composition.
Uses D1994 literal backend; generic two-work-tape source emits transformed raw bits.
Both source and target phases terminate early. No host transform executes during run."""
from pathlib import Path
import sys,itertools,random
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'C1993_C2000/D1994'))
from virtual_wrapper import N,Compiler,SCANS,YES,NO,mvstate,virtual,snap_target,SUFFIX
class Pipeline(Compiler):
    def __init__(self,P,E):
        super().__init__(E);z=N.parse(P,2);assert z is not None
        self.sq,self.srows=z;self.initial=('p_left1',)
        self.fast=True
        for s in range(self.sq):
            for a in range(4):
                rr=self.srows[N.scan_index(s,a,(0,0))]
                for w in itertools.product(range(3),repeat=2):
                    r=self.srows[N.scan_index(s,a,w)];x=r.actions
                    if x[:2]!=w or x[3:5]!=(1,1) or r.dest!=rr.dest or x[2]!=rr.actions[2] or x[5]!=rr.actions[5]:self.fast=False
    def pnext(self,s):return ('finish1',) if s==self.sq else NO if s==self.sq+1 else ('p_fast' if self.fast else 'p_read',s)
    def row(self,st,a,w):
        tag,*v=st;wr=list(w);ms=[1]*5
        def ret(nxt,write=None,move=None,inputmove=1):
            if write:
                for j,x in write:wr[j]=x
            if move:
                for j,x in move:ms[j]=x
            return nxt,tuple(wr)+(inputmove,)+tuple(ms)
        if tag=='p_left1':return ret(('p_left2',),((0,2),),((0,2),))
        if tag=='p_left2':return ret(('p_init',0),((0,1),),((0,2),))
        if tag=='p_init':
            i=v[0];val=(2,0,2,0,2)[i]
            return ret(('p_init',i+1),((1,val),),((1,2),)) if i<4 else ret(mvstate(1,4,0,self.pnext(0)),((1,val),))
        if tag=='p_fast':
            s=v[0];r=self.srows[N.scan_index(s,a,(0,0))];ac=r.actions
            if ac[5]:return ret(('p_fastout',r.dest,ac[5]),((0,1),),((0,2),),ac[2])
            return ret(self.pnext(r.dest),inputmove=ac[2])
        if tag=='p_fastout':return ret(self.pnext(v[0]),((0,v[1]),),((0,2),))
        if tag=='p_read':return ret(('p_gh',v[0],a,-1,-1))
        if tag in ('p_gs0','p_gf0','p_gs1','p_gf1'):
            d,acts=super().row((tag[2:],*v),a,w)
            return (('p_'+d[0],*d[1:]) if isinstance(d,tuple) else d),acts
        if tag=='p_gh':
            s,aa,x,y=v
            if w[1] in (1,2):return ret(('p_gs0',s,aa,x,y),move=((1,2),))
            if x<0 or y<0:return ret(NO)
            rr=self.srows[N.scan_index(s,aa,(x,y))];ac=rr.actions
            data=(rr.dest,ac[0],ac[1],ac[3],ac[4],'p')
            if ac[5]:return ret(('p_append',1,ac[5],data),((1,1),(0,1)),((1,2),(0,2)),ac[2])
            return ret(('p_append',1,0,data),((1,1),),((1,2),),ac[2])
        if tag=='p_append':
            i,o,data=v;val=(1,0,1,0,1)[i]
            extraW=((0,o),) if i==1 and o else ();extraM=((0,2),) if i==1 and o else ()
            if i<4:return ret(('p_append',i+1,0,data),((1,val),)+extraW,((1,2),)+extraM)
            return ret(mvstate(1,4,0,('rew',('seek',data,0))),((1,val),))
        if tag=='moveflag' and len(v[0])==6:
            data,j,orig=v;off=2+2*j;d=data[3+j]
            nxt=('seek',data,1) if j==0 else self.pnext(data[0]);rew=('rew',nxt)
            if d==1 or (d==0 and orig):return ret(mvstate(1,off,0,rew),((1,2),))
            return ret(mvstate(1,5,d,('markdest',j,rew)),((1,1),))
        if tag=='finish1':return ret(('finish2',),((0,2),),((0,2),))
        if tag=='finish2':return ret(mvstate(0,3,0,('p_irew',)),((0,2),))
        if tag=='p_irew':
            if w[0]==2:return ret(('clear_scan',))
            return ret(mvstate(0,2,0,st)) if w[0]==1 else ret(NO)
        if tag=='clear_scan':
            if w[1] in (1,2):return ret(mvstate(1,5,2,st))
            return ret(mvstate(1,5,0,('clear_back',)))
        if tag=='clear_back':
            if w[1]==2:return ret(('init',0)) # base init reinitializes origin and starts target
            if w[1]!=1:return ret(NO)
            return ret(('erase',1),((1,0),),((1,2),))
        if tag=='erase':
            i=v[0]
            if i<4:return ret(('erase',i+1),((1,0),),((1,2),))
            return ret(mvstate(1,9,0,('clear_back',)),((1,0),))
        return super().row(st,a,w)
    def compile(self):
        states=[self.initial];idx={self.initial:0}
        deps={'copy':(-1,), 'irew':(0,), 'read1':(0,), 'read2':(0,), 'gh':(1,2,3,4),'gs0':(1,),'gf0':(1,),'gs1':(1,),'gf1':(1,), 'rew':(1,), 'seek':(1,), 'flag':(1,), 'markdest':(1,),
            'p_fast':(-1,), 'p_read':(-1,), 'p_gh':(1,), 'p_gs0':(1,), 'p_gf0':(1,), 'p_gs1':(1,), 'p_gf1':(1,), 'p_irew':(0,), 'clear_scan':(1,), 'clear_back':(1,)}
        for st in states:
            dep=deps.get(st[0],())
            for vals in itertools.product(*(range(4) if j==-1 else range(3) for j in dep)):
                a=0;ww=[0]*5
                for j,x in zip(dep,vals):
                    if j==-1:a=x
                    else:ww[j]=x
                dst,_=self.row(st,a,ww)
                if dst not in (YES,NO) and dst not in idx:idx[dst]=len(states);states.append(dst)
        q=len(states);print('pipeline states',q,'source states',self.sq,'fast',self.fast,flush=True);wq=N.width(q);out=bytearray(b'\x01')*q+bytearray(b'\x00')
        for st in states:
            for a,w in SCANS:
                dst,acts=self.row(st,a,w);z=q if dst==YES else q+1 if dst==NO else idx[dst]
                out.extend(N.bits(z,wq))
                for x in acts:out.extend(N.bits(x,2))
        out.append(1);self.states=states;self.idx=idx;self.q=q;self.E=out
        assert len(out)==q+2+q*972*(wq+22)
        return out
# Actual two-work-tape literal source building tools.
def compile_source(initial,step):
    states=[initial];idx={initial:0}
    scans=list(itertools.product(range(4),itertools.product(range(3),repeat=2)))
    for st in states:
        for a,w in scans:
            d,*_=step(st,a,w)
            if d not in (YES,NO) and d not in idx:idx[d]=len(states);states.append(d)
    q=len(states);rows=[]
    for st in states:
        for a,w in scans:
            d,ac=step(st,a,w);rows.append(N.Row(q if d==YES else q+1 if d==NO else idx[d],ac))
    E=N.serialize(rows,q,2);assert N.parse(E,2)==(q,tuple(rows));return E,q,rows
# Native cleanup filter: remove exact raw tautological clause pattern only at
# actual clause start, stream all other bits; flush at most fixed 24-bit prefix.
def filter_step(st,a,w):
    tag,*v=st
    def r(d,im=1,o=0):return d,tuple(w)+(im,1,1,o)
    if tag=='start':return r(('try',0),2)
    if tag=='try':
        i=v[0]
        if a==3:
            return r(YES if i==0 else ('flush',tuple(SUFFIX[:i]),YES))
        if a not in(1,2):return r(NO)
        b=a-1
        if b==SUFFIX[i]:return r(('try',0 if i+1==len(SUFFIX) else i+1),2)
        data=tuple(SUFFIX[:i])+(b,);tail=data[len(data)//3*3:]
        end=(len(data)%3==0 and tuple(data[-3:])==(0,0,1))
        nxt=('try',0) if end else ('stream',tail)
        return r(('flush',data,nxt),2)
    if tag=='flush':
        data,nxt=v
        return r(nxt if len(data)==1 else ('flush',data[1:],nxt),1,1+data[0])
    if tag=='stream':
        tail=v[0]
        if a==3:return r(YES)
        if a not in (1,2):return r(NO)
        b=a-1;new=tail+(b,)
        nxt=('try',0) if new==(0,0,1) else ('stream',() if len(new)==3 else new)
        return r(nxt,2,1+b)
    raise AssertionError(st)
def busy_step(st,a,w):
    # Literal identity source exercising both packed work tapes; source heads
    # move/write physically even though emitted raw output simply copies input.
    if a==3:return YES,(2,1,1,2,0,0)
    if a==0:return ('busy',),(2,1,2,0,2,0)
    return ('busy',),(a,3-a,2,2,0 if a==1 else 2,a)
def src_snap(M):return M.s,M.h,tuple(M.head),tuple(tuple(sorted((i,x) for i,x in t.items() if x)) for t in M.tapes),tuple(M.out)
def source_run(P,F):
    q,rows=N.parse(P,2);M=N.Machine(F,2,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);hist=[src_snap(M)]
    while M.s<q:
        M.step();hist.append(src_snap(M));assert M.t<10000
    assert M.s==q
    return tuple(M.out),hist
# Actual one-state target, enters YES iff sees right wall, work tapes move/write.
def target():
    q=1;rows=[]
    for a,w in SCANS:
        d=q if a==3 else 0;rows.append(N.Row(d,(1,2,1,2,1,2,2,0 if a==0 else 2,2,0,2)))
    return N.serialize(rows,q,5),q,tuple(rows)
def replay(C,F,K,ph,hist,q,sink=None):
    from virtual_wrapper import packed
    M=N.Machine(F,5,C.q,C.literal_row);pc=[];tc=[];t0=None
    def emit():
        if sink is not None:sink((M.t,M.s,M.h,tuple(M.head),tuple(tuple(sorted((i,x) for i,x in z.items() if x)) for z in M.tapes)))
    emit()
    while M.s<C.q:
        st=C.states[M.s]
        if st[0] in ('p_read','p_fast','finish1'):
            H,L=packed(M);out=[];k=2
            while k<M.head[0]:
                assert M.tapes[0].get(k,0)==1;out.append(M.tapes[0].get(k+1,0)-1);k+=2
            pc.append((C.sq if st[0]=='finish1' else st[1],M.h,tuple(H),tuple(tuple(sorted(z.items())) for z in L),tuple(out)))
        if st[0]=='read1':
            if t0 is None:
                t0=M.t;H,L=packed(M);assert H==[0,0] and L==[{},{}] and all(not any(z.values()) for z in M.tapes[2:])
            tc.append(virtual(M,st[1]))
        M.step();emit();assert M.t<128*(len(F)+len(K)+2+(len(ph)+2)**2+(len(hist)+2)**2)
    tc.append(virtual(M,q if M.s==C.q else q+1));assert tc==hist
    assert pc==ph,(pc[:2],ph[:2]);return len(ph)-1,len(hist)-1,M.t,t0,len(pc),len(tc)
def run(C,P,E,F):
    K,ph=source_run(P,F);q,rows=N.parse(E,5);T=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);hist=[snap_target(T)]
    while T.s<q:T.step();hist.append(snap_target(T));assert T.t<10000
    return (K,*replay(C,F,K,ph,hist,q))
if __name__=='__main__':
    E,q,rows=target()
    if 'filter' in sys.argv:
        P,pq,_=compile_source(('start',),filter_step);cases=[N.encode_formula((((0,1),(0,0)),((1,1),),((0,1),(0,0)))),N.encode_formula((((0,1),),)),SUFFIX,()]
    else:
        P,pq,_=compile_source(('busy',),busy_step);cases=[N.encode_formula((((0,1),),)),(),N.encode_formula((((0,1),(1,0)),))]
    C=Pipeline(P,E);wire=C.compile();assert N.parse(wire,5) is not None
    totals=[0]*6
    for F in cases:
        K,*v=run(C,P,E,F);totals=[a+b for a,b in zip(totals,v)]
        if 'filter' in sys.argv:
            if F==cases[0]:assert K==N.encode_formula((((1,1),),))
            elif F==SUFFIX:assert K==()
            else:assert K==F
        else:assert K==F
    print('literal serialized bits',len(wire),'cases',len(cases),'source/target/physical steps, preprocessing cutoff, source/target exact checkpoints',totals)
