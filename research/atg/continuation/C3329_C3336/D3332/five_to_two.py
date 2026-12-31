"""Actual historical five-work decision code -> two-work sign code.
Source-specific finite control; no source interpreter runs during target.
Two-work output action unused intentionally (tentative decision sign)."""
from pathlib import Path
from itertools import product
from collections import deque
from array import array
import sys,hashlib
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C1201'))
import native_wrapper1130 as N
COL=15
class Compiler:
    def __init__(self,E):
        parsed=N.parse(E,5)
        if parsed is None:raise ValueError('invalid source code')
        self.q0,self.rows=parsed
        self.states=[('init',0)];self.idx={self.states[0]:0}
        self.table=[];self.actions=array('B')
        # Enumerate all actual 36 scan inputs of EVERY running state,
        # including off-invariant physical scans.
        for z in self.states:
            for a,w,v in product(range(4),range(3),range(3)):
                d,act=self.step(z,a,w,v)
                if d in (N.YES,N.NO):
                    self.table.append(-1 if d==N.YES else -2)
                else:
                    if d not in self.idx:
                        self.idx[d]=len(self.states);self.states.append(d)
                    self.table.append(self.idx[d])
                self.actions.extend(act)
        self.q=len(self.states)
        for i,d in enumerate(self.table):
            if d<0:self.table[i]=self.q+(d==-2)
    def row(self,s,a,w):
        i=N.scan_index(s,a,w);return N.Row(self.table[i],tuple(self.actions[6*i:6*i+6]))
    def step(self,z,a,w,v):
        # work0 write, work1 unchanged, original input move,
        # work0 move, work1 stay, output none
        def ret(d,g=1,b=w,im=1):return d,(b,v,im,g,1,0)
        def skip(k,next_):
            return ret(next_) if k==0 else ret(('skip',k-1,next_),2)
        def rewind(next_):return ret(('rew',next_),0)
        def find(ctx,i):return skip(3*i+3,('at',ctx,i))
        tag=z[0]
        if tag=='init':
            i=z[1];seq=(2,)+tuple(b for _ in range(5)for b in (0,0,1))+(2,)
            if i<len(seq)-1:return ret(('init',i+1),2,seq[i])
            return ret(('rew',('boundary',0)),0,2)
        if tag=='skip':
            _,k,nxt=z
            if k:return ret(('skip',k-1,nxt),2)
            return ret(nxt)
        if tag=='rew':
            nxt=z[1]
            return ret(nxt) if w==2 else ret(z,0)
        if tag=='boundary':
            s=z[1]
            # one extra all-zero column each round; begin at left sentinel
            if w!=2:return ret(N.NO)
            return ret(('right',s),2)
        if tag=='right':
            if w!=2:return ret(z,2)
            return ret(('append',z[1],1),2,0)
        if tag=='append':
            _,s,i=z
            if i<COL:return ret(('append',s,i+1),2,0)
            return ret(('rew',('beginread',s,0,())),0,2)
        if tag=='beginread':
            _,s,i,acc=z
            return find(('r',s,acc),i)
        if tag=='beginwrite':
            _,d,ac,i=z
            return find(('w',d,ac),i)
        if tag=='at':
            _,ctx,i=z
            if w==0:return skip(COL,('at',ctx,i))
            if w!=1:return ret(N.NO)
            if ctx[0]=='r':return ret(('rback',ctx,i),0)
            return ret(('wback',ctx,i),0)
        if tag=='rback':return ret(('rhigh',z[1],z[2]),0)
        if tag=='rhigh':
            if w>1:return ret(N.NO)
            return ret(('rlow',z[1],z[2],w),2)
        if tag=='rlow':
            _,ctx,i,hi=z;val=2*hi+w
            if w>1 or val>2:return ret(N.NO)
            _,s,acc=ctx;acc=acc+(val,)
            nxt=('beginread',s,i+1,acc) if i<4 else ('choose',s,acc)
            return rewind(nxt)
        if tag=='choose':
            _,s,acc=z;r=self.rows[N.scan_index(s,a,acc)]
            return ret(('beginwrite',r.dest,r.actions,0))
        if tag=='wback':return ret(('whigh',z[1],z[2]),0)
        if tag=='whigh':
            _,ctx,i=z;ac=ctx[2]
            return ret(('wlow',ctx,i),2,ac[i]//2)
        if tag=='wlow':
            _,ctx,i=z;ac=ctx[2]
            return ret(('wmark',ctx,i),2,ac[i]%2)
        if tag=='wmark':
            _,ctx,i=z;ac=ctx[2];mv=ac[6+i]
            nxt=('after',ctx,i)
            if mv==1:return rewind(nxt)
            return ret(('move',ctx,i,mv,COL-1),mv,0)
        if tag=='move':
            _,ctx,i,mv,k=z
            if w==2:
                if mv==0:return skip(3*i+3,('set',ctx,i))
                return ret(N.NO)
            if k:return ret(('move',ctx,i,mv,k-1),mv)
            return ret(('set',ctx,i))
        if tag=='set':
            _,ctx,i=z
            if w!=0:return ret(N.NO)
            return ret(('rew',('after',ctx,i)),0,1)
        if tag=='after':
            _,ctx,i=z;_,d,ac=ctx
            return ret(('beginwrite',d,ac,i+1) if i<4 else ('finish',d,ac))
        if tag=='finish':
            _,d,ac=z
            dest=N.YES if d==self.q0 else N.NO if d==self.q0+1 else ('boundary',d)
            return ret(dest,im=ac[5])
        raise AssertionError(z)
    def wire(self):
        return N.serialize([self.row(s,a,(w,v))for s in range(self.q)for a,w,v in product(range(4),range(3),range(3))],self.q,2)
    def decode_grid(self,m):
        t=m.tapes[0]
        assert t.get(0,0)==2
        cells=[];h=1
        while t.get(h,0)!=2:
            row=[]
            for i in range(5):
                y,z,b=(t.get(h+3*i+j,0)for j in range(3))
                assert y in (0,1) and z in (0,1) and b in (0,1) and 2*y+z<3
                row.append((2*y+z,b))
            cells.append(row);h+=COL
            assert len(cells)<10000
        tapes=[{i:row[j][0]for i,row in enumerate(cells)if row[j][0]}for j in range(5)]
        heads=[]
        for j in range(5):
            hs=[i for i,row in enumerate(cells)if row[j][1]]
            assert len(hs)==1;heads+=hs
        return tapes,heads,len(cells)

def run_compare(C,F,T,check_wire=None):
    m=N.Machine(F,5,C.q0,lambda s,a,w:C.rows[N.scan_index(s,a,w)])
    p=N.Machine(F,2,C.q,C.row if check_wire is None else check_wire)
    # Run to exact first boundary after initializer, then one macro at time.
    while p.s<C.q and C.states[p.s]!=('boundary',0):p.step()
    assert p.t<1000 and p.s<C.q
    for i in range(T):
        if m.s>=m.q:break
        m.step();t0=p.t
        while p.s<C.q:
            p.step()
            if p.s<C.q and C.states[p.s][0]=='boundary':break
        if m.s<m.q:assert p.s<C.q and C.states[p.s]==('boundary',m.s)
        else:assert p.s==C.q+(m.s==m.q+1)
        tapes,heads,W=C.decode_grid(p)
        assert tapes==[{i:x for i,x in t.items()if x}for t in m.tapes]
        assert heads==m.head and p.h==m.h
        assert W==i+2
        assert p.t-t0 <= 1000*(i+2)
    return m,p
