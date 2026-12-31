"""Native historical five-work -> five-work clocked decision compiler.
Two source work tapes are represented on one physical tape; the fourth
index physical tape contains the source-step cap. Direct tracks 0..2 and
input head ordinary. Materialized rows only on native execution."""
from pathlib import Path
from itertools import product
from array import array
import hashlib,sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C1201'), str(R/'C3337_C3344/R3341')]
import native_wrapper1130 as N
from watchdog import Wrapper
YES,NO=N.YES,N.NO
SCANS=list(product(range(4),product(range(3),repeat=5)))
COL=6
class Capped:
    def __init__(self,E,h,build=True):
        p=N.parse(E,5)
        if p is None: raise ValueError('bad native source')
        self.sq,self.src=p;self.h=h
        assert h>=1
        # Reuse exact existing blank-start cap prelude, not its two-work simulation.
        self.pre=Wrapper.__new__(Wrapper);self.pre.h=h
        S=[('p',('start',))];ids={S[0]:0}
        for st in S:
            if st[0]=='choose': scans=SCANS
            elif st[0]=='p':
                scans=product(range(4),((0,0,*w) for w in product(range(3),repeat=3)))
                # product consumes the finite iterable into pools
            else:scans=((0,(0,0,0,x,y)) for x,y in product(range(3),repeat=2))
            for a,w in scans:
                d,_=self.sym(st,a,w)
                if isinstance(d,tuple) and d not in ids:
                    ids[d]=len(S);S.append(d)
        self.states=S;self.ids=ids;self.q=len(S)
        if build:self.materialize()
    def sym(self,st,a,w):
        W=list(w);M=[1]*5;im=1;k=st[0]
        def ret(d):return d,tuple(W)+(im,)+tuple(M)
        def grid(d,mv=1,v=None):
            M[3]=mv
            if v is not None:W[3]=v
            return ret(d)
        def skip(j,d):return grid(d) if not j else grid(('skip',j-1,d),2)
        def rewind(d):return grid(('rew',d),0)
        def find(ctx,i):return skip(3*i+3,('at',ctx,i))
        b=w[3]
        if k=='p':
            d,acts=self.pre.sym(st[1],a,w)
            assert isinstance(d,tuple)
            return (('init',0) if d==('sim',0) else ('p',d)),acts
        if k=='init':
            seq=(2,0,0,1,0,0,1,2);i=st[1]
            return grid(('init',i+1),2,seq[i]) if i+1<len(seq) else grid(('rew',('boundary',0)),0,2)
        if k=='rew':
            return grid(st[1]) if b==2 else grid(st,0)
        if k=='skip':
            _,j,d=st
            return skip(j,d)
        if k=='boundary':
            if b!=2:return ret(NO)
            if w[4]!=1:return ret(NO) # exhausted source-step cap
            W[4]=0;M[4]=2
            return grid(('right',st[1]),2)
        if k=='right':
            return grid(st,2) if b!=2 else grid(('append',st[1],1),2,0)
        if k=='append':
            _,s,j=st
            return grid(('append',s,j+1),2,0) if j<COL else grid(('rew',('read',s,0,())),0,2)
        if k=='read':
            _,s,i,acc=st
            return find(('r',s,acc),i)
        if k=='write':
            _,d,ac,i=st
            return find(('w',d,ac),i)
        if k=='at':
            _,ctx,i=st
            if b==0:return skip(COL,st)
            if b!=1:return ret(NO)
            return grid(('rback' if ctx[0]=='r' else 'wback',ctx,i),0)
        if k=='rback':return grid(('rhigh',st[1],st[2]),0)
        if k=='rhigh':
            return ret(NO) if b>1 else grid(('rlow',st[1],st[2],b),2)
        if k=='rlow':
            _,ctx,i,hi=st;v=2*hi+b
            if b>1 or v>2:return ret(NO)
            _,s,acc=ctx;acc+=(v,)
            d=('read',s,i+1,acc) if i==0 else ('choose',s,acc)
            return rewind(d)
        if k=='choose':
            _,s,acc=st
            rr=self.src[N.scan_index(s,a,w[:3]+acc)]
            ac=rr.actions
            W[:3]=ac[:3];im=ac[5];M[:3]=ac[6:9]
            # Direct source writes/moves plus input happen only now, exactly once;
            # packed action values already read before either packed track update.
            return ret(('write',rr.dest,(ac[3],ac[4],ac[9],ac[10]),0))
        if k=='wback':return grid(('whigh',st[1],st[2]),0)
        if k=='whigh':
            _,ctx,i=st
            return grid(('wlow',ctx,i),2,ctx[2][i]//2)
        if k=='wlow':
            _,ctx,i=st
            return grid(('wmark',ctx,i),2,ctx[2][i]%2)
        if k=='wmark':
            _,ctx,i=st;mv=ctx[2][i+2]
            if mv==1:return rewind(('after',ctx,i))
            return grid(('move',ctx,i,mv,COL-1),mv,0)
        if k=='move':
            _,ctx,i,mv,j=st
            if b==2:return skip(3*i+3,('set',ctx,i)) if mv==0 else ret(NO)
            return grid(('move',ctx,i,mv,j-1),mv) if j else grid(('set',ctx,i))
        if k=='set':
            _,ctx,i=st
            return ret(NO) if b!=0 else grid(('rew',('after',ctx,i)),0,1)
        if k=='after':
            _,ctx,i=st;_,d,ac=ctx
            if i==0:return ret(('write',d,ac,1))
            return ret(YES if d==self.sq else NO if d==self.sq+1 else ('boundary',d))
        raise AssertionError(st)
    def materialize(self):
        self.dst=array('I');self.act=bytearray()
        # literal serialized digest, exact row order
        h=hashlib.sha256();h.update(b'\x01'*self.q+b'\0')
        wid=N.width(self.q);dc={};ac={}
        for st in self.states:
            for a,w in SCANS:
                d,x=self.sym(st,a,w)
                y=self.q if d==YES else self.q+1 if d==NO else self.ids[d]
                self.dst.append(y);self.act.extend(x)
                if y not in dc:dc[y]=bytes(N.bits(y,wid))
                if x not in ac:ac[x]=bytes(z for t in x for z in N.bits(t,2))
                h.update(dc[y]);h.update(ac[x])
        h.update(b'\x01');self.digest=h.hexdigest()
        self.nbits=self.q+2+len(self.dst)*(wid+22)
    def row(self,s,a,w):
        j=N.scan_index(s,a,w)
        return N.Row(self.dst[j],tuple(self.act[11*j:11*j+11]))
    def decode(self,m):
        t=m.tapes[3];assert t[0]==2
        cells=[];j=1
        while t.get(j,0)!=2:
            cells.append(tuple((2*t.get(j+3*i,0)+t.get(j+3*i+1,0),t.get(j+3*i+2,0)) for i in range(2)))
            j+=6;assert len(cells)<100000
        tapes=[{j:r[i][0] for j,r in enumerate(cells) if r[i][0]} for i in range(2)]
        heads=[]
        for i in range(2):
            hh=[j for j,r in enumerate(cells) if r[i][1]];assert len(hh)==1;heads+=hh
        return tapes,heads,len(cells)
def fixture(q=1):
    rows=[]
    for s in range(q):
        for a,w in SCANS:
            # exercise all five source tracks and all three head actions.
            # malformed / empty input terminal negative; first bit chooses YES or live.
            if a==0:des=0;im=2;mv=(0,2,1,0,2);wr=(1,2,1,2,1)
            elif a==3:des=q+1;im=1;mv=(2,0,2,2,0);wr=(0,1,2,1,2)
            elif a==1:des=q;im=2;mv=(2,0,1,2,0);wr=(2,0,1,1,2)
            else:des=0;im=1;mv=(1,2,0,0,2);wr=(1,2,0,1,0)
            rows.append(N.Row(des,wr+(im,)+mv))
    return N.serialize(rows,q,5)
def test(C,F):
    src=N.Machine(F,5,C.sq,lambda s,a,w:C.src[N.scan_index(s,a,w)])
    mac=N.Machine(F,5,C.q,C.row)
    for _ in range(100000):
        if C.states[mac.s]==('boundary',0):break
        mac.step()
    else:raise AssertionError('prelude')
    B=(len(F)+2)**C.h
    assert mac.h==0 and mac.head==[0,0,0,0,1]
    assert [mac.tapes[i] for i in range(3)]==[{}, {}, {}] or all(not any(mac.tapes[i].values())for i in range(3))
    assert all(mac.tapes[4].get(j)==1 for j in range(1,B+1))
    prep=mac.t
    for t in range(B):
        src.step();old=mac.t
        while mac.s<mac.q:
            mac.step()
            if mac.s<mac.q and C.states[mac.s][0]=='boundary':break
        assert mac.t-old<=300*(t+2),(mac.t-old,t)
        if src.s<src.q:assert mac.s<mac.q and C.states[mac.s]==('boundary',src.s)
        else:assert mac.s==mac.q+(src.s==src.q+1)
        tapes,heads,cols=C.decode(mac)
        assert tapes==[{j:b for j,b in mem.items() if b}for mem in src.tapes[3:]]
        assert heads==src.head[3:] and mac.head[:3]==src.head[:3]
        assert mac.h==src.h and cols==t+2
        assert all({j:b for j,b in mac.tapes[i].items() if b}=={j:b for j,b in src.tapes[i].items() if b}for i in range(3))
        assert mac.head[4]==t+2
        if src.s>=src.q:break
    if src.s<src.q:
        mac.step();assert mac.s==mac.q+1
    return src.s,mac.s,src.t,mac.t,prep
if __name__=='__main__':
    for h in (1,2):
        C=Capped(fixture(),h)
        print('table',h,C.q,len(C.dst),C.nbits,C.digest,flush=True)
        for n in range(4):
            for F in product(range(2),repeat=n):
                s,m,t,u,p=test(C,F)
                print('case',h,F,s,m,t,u,p,flush=True)
