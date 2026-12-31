"""Actual query-as-data five-work decision-code simulator.
Contract: work0 blank/head0, work1 binary query between two trit2
sentinels, head at left sentinel (possibly after persistent metadata).
Original raw read-only input ignored and unchanged. Return symbolic
YES/NO with work0 cleared/head0 and work1 unchanged/head at left marker.
No witness output by query calls; enclosing wrapper emits final bits."""
from pathlib import Path
from itertools import product
from array import array
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/D3332'))
from five_to_two import Compiler,N,COL
START=('core','L',('init',0))

class QueryKernel:
    def __init__(self,E):
        p=N.parse(E,5)
        if p is None:raise ValueError('invalid original five-work code')
        self.q0,self.rows=p
    def step(self,z,a,w,v):
        # w=grid scratch tape0; v=query tape1; a=original raw input (ignored).
        # target actions write0,write1,input move,move0,move1,out
        def ret(d,m0=1,m1=1,b=w):return d,(b,v,1,m0,m1,0)
        def after(side,d):
            if isinstance(d,str):
                if w!=2:return ret(N.NO) # completed valid grid at left sentinel
                return ret(('clear_find',side,d),2)
            return ret(('core',side,d))
        tag=z[0]
        if tag=='core':
            _,side,old=z
            if side=='L':
                if v!=2:return ret(N.NO)
                virt=0
            elif side=='R':
                if v!=2:return ret(N.NO)
                virt=3
            else:
                if v not in (0,1):return ret(N.NO)
                virt=v+1
            d,act=Compiler.step(self,old,virt,w,v)
            # Ordinary grid operations preserve query. Only finish carries
            # actual virtual input move, which is diverted to tape1.
            if old[0]!='finish':
                dest=d if isinstance(d,str)else ('core',side,d)
                return dest,(act[0],v,1,act[3],1,0)
            im=act[2]
            if im==1 or (im==0 and side=='L') or (im==2 and side=='R'):
                return after(side,d)
            return ret(('arrive',im,d),m1=im)
        if tag=='arrive':
            _,mv,d=z
            side=('L' if mv==0 else 'R')if v==2 else 'D'
            return after(side,d)
        if tag=='clear_find':
            _,side,d=z
            # Start one cell right of scratch's left marker. Scan to right
            # marker, erase it, then erase EVERY grid cell moving left.
            if w==2:return ret(('clear_left',side,d),0,b=0)
            return ret(z,2)
        if tag=='clear_left':
            _,side,d=z
            if w!=2:return ret(z,0,b=0)
            # Erase left marker at physical scratch origin; preserve query.
            if side=='L':
                if v!=2:return ret(N.NO,b=0)
                return ret(d,b=0)
            return ret(('qrew',d),m1=0,b=0)
        if tag=='qrew':
            # From data or right marker move left until first left marker.
            if v==2:return ret(z[1])
            return ret(z,m1=0)
        raise AssertionError(z)

class QueryCompiler(QueryKernel):
    def __init__(self,E):
        super().__init__(E)
        self.states=[START];self.idx={START:0};self.table=[];self.actions=array('B')
        # All 36 historical two-work scan combinations per state.
        for z in self.states:
            for a,w,v in product(range(4),range(3),range(3)):
                d,act=self.step(z,a,w,v)
                if d in (N.YES,N.NO):
                    self.table.append(-1 if d==N.YES else -2)
                else:
                    if d not in self.idx:self.idx[d]=len(self.states);self.states.append(d)
                    self.table.append(self.idx[d])
                self.actions.extend(act)
        self.q=len(self.states)
        for i,d in enumerate(self.table):
            if d<0:self.table[i]=self.q+(d==-2)
    def row(self,s,a,w):
        i=N.scan_index(s,a,w);return N.Row(self.table[i],tuple(self.actions[6*i:6*i+6]))
    def wire(self):
        return N.serialize([self.row(s,a,(w,v))for s in range(self.q)for a,w,v in product(range(4),range(3),range(3))],self.q,2)

def prepare(m,Q,meta):
    assert all(x in (0,1)for x in Q)and all(x in (0,1)for x in meta)
    x=tuple(meta)+(2,)+tuple(Q)+(2,)
    m.tapes[1]=dict(enumerate(x));m.head[1]=len(meta)
    return x
def mem(t):return {i:x for i,x in t.items()if x}

def compare(C,Q,F,meta,T,row=None):
    m=N.Machine(Q,5,C.q0,lambda s,a,w:C.rows[N.scan_index(s,a,w)])
    p=N.Machine(F,2,C.q,C.row if row is None else row)
    payload=prepare(p,Q,meta)
    # Ensure native read-only F is genuinely irrelevant, including its head.
    p.h=len(F)+1
    old_input=p.h
    # Advance exactly to first macro boundary; target initializes scratch.
    for _ in range(1000):
        if p.s<C.q and C.states[p.s]==('core','L',('boundary',0)):break
        p.step()
    else:raise AssertionError('initialization')
    for i in range(T):
        if m.s>=m.q:break
        m.step();t0=p.t
        while p.s<C.q:
            p.step()
            if p.s<C.q and C.states[p.s][0]=='core' and C.states[p.s][2][0]=='boundary':break
            assert p.t-t0<2000*(i+2)
        assert p.h==old_input and p.out==[]
        assert mem(p.tapes[1])==mem(dict(enumerate(payload)))
        if m.s<m.q:
            assert p.s<C.q and C.states[p.s][2]==('boundary',m.s)
            assert p.head[1]==len(meta)+m.h
            assert C.states[p.s][1]==('L' if m.h==0 else 'R' if m.h==len(Q)+1 else 'D')
            tapes,heads,W=Compiler.decode_grid(C,p)
            assert tapes==[mem(t)for t in m.tapes] and heads==m.head and W==i+2
        else:
            assert p.s==C.q+(m.s==m.q+1)
            assert p.head==[0,len(meta)]and not mem(p.tapes[0])
    return m,p

class ChoiceCompiler(QueryCompiler):
    """Standalone one-query greedy choice output. Not a verifier or
    complete witness finder. Source YES (child exists) emits0, NO emits1.
    Wrapper can instead intercept QueryKernel's sign for further queries."""
    def step(self,z,a,w,v):
        d,act=super().step(z,a,w,v)
        cleanup=(z[0]=='qrew' and v==2)or(z[0]=='clear_left' and w==2 and v==2 and z[1]=='L')
        if d in (N.YES,N.NO)and cleanup:
            # The single output append is the literal historical action.
            return N.YES,act[:5]+(1 if d==N.YES else 2,)
        return d,act
