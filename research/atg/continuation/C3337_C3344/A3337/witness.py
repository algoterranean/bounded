"""Native TWO-work output program W_e, greedy literal raw child queries.
Query-as-data simulator interface supplied by D3340; no host SAT in wrapper.
"""
from pathlib import Path
from itertools import product
from array import array
import sys,hashlib
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C1201'))
import native_wrapper1130 as N
YES,NO=N.YES,N.NO
START=('init',)
def put(bits,nxt):return ('put',tuple(bits),nxt)
def tok(x):return tuple(N.bits(x,3))
def local(z,a,w,v):
    """Own phase: work0 scratch, work1 persistent raw query + metadata."""
    W=[w,v];M=[1,1];im=1;out=0
    def ret(d):return d,(W[0],W[1],im,M[0],M[1],out)
    k=z[0]
    if k=='init':
        W[1]=2;M[1]=2;im=2;return ret(('width',0,0))
    if k=='width':
        _,i,p=z
        if a==3:
            if i:return ret(NO)
            return ret(('widthend',))
        if a not in (1,2):return ret(NO)
        p=2*p+(a-1);i+=1;im=2
        if i<3:return ret(('width',i,p))
        if p==4:W[1]=1;M[1]=2;return ret(('width',0,0))
        M[1]=0;return ret(('widthback',))
    if k=='widthback':
        if v==2:M[1]=2;return ret(('width',0,0))
        M[1]=0;return ret(z)
    if k=='widthend':
        if v==1:M[1]=2;return ret(z)
        if v!=0:return ret(NO)
        W[1]=2;M[1]=2;return ret(('inputback',))
    if k=='inputback':
        if a==0:im=2;return ret(('copy',))
        im=0;return ret(z)
    if k=='copy':
        if a==3:W[1]=2;M[1]=0;return ret(('qback',))
        if a not in(1,2):return ret(NO)
        W[1]=a-1;M[1]=2;im=2;return ret(z)
    if k=='qback':
        if v==2:return ret(('round',))
        M[1]=0;return ret(z)
    if k=='round':
        # head at query-left marker; work0 blank
        W[0]=2;M[0]=2;M[1]=0;return ret(('metaback',))
    if k=='metaback':
        if v==2:M[1]=2;return ret(('count',))
        M[1]=0;return ret(z)
    if k=='count':
        if v==2:return ret(YES) # all n output bits already emitted
        W[0]=1;M[0]=2;M[1]=2
        if v==1:W[1]=0;return ret(('toquery',))
        return ret(z)
    if k=='toquery':
        if v==2:M[1]=2;return ret(('toend',))
        M[1]=2;return ret(z)
    if k=='toend':
        if v==2:return ret(put(tok(0)+tok(3),('strokeBack',)))
        M[1]=2;return ret(z)
    if k=='put':
        _,bits,nxt=z
        W[1]=bits[0];M[1]=2
        return ret(put(bits[1:],nxt)if len(bits)>1 else nxt)
    if k=='strokeBack':
        if w==2:M[0]=2;return ret(('stroke',))
        M[0]=0;return ret(z)
    if k=='stroke':
        if w==1:M[0]=2;return ret(put(tok(4),('stroke',)))
        return ret(put(tok(5)+tok(1),('seal',)))
    if k=='seal':
        W[1]=2;M[1]=0;M[0]=0;return ret(('wipe',))
    if k=='wipe':
        W[0]=0
        if w==2:return ret(('qbackcall',))
        M[0]=0;return ret(z)
    if k=='qbackcall':
        if v==2:return ret(('call_start',))
        M[1]=0;return ret(z)
    if k=='flipStart':M[1]=2;return ret(('flipEnd',))
    if k=='flipEnd':
        if v==2:M[1]=0;return ret(('revtoken',0,0,'close'))
        M[1]=2;return ret(z)
    if k=='revtoken':
        _,i,p,mode=z
        if v>1:return ret(NO)
        p+=v<<i;i+=1;M[1]=0
        if i<3:return ret(('revtoken',i,p,mode))
        if mode=='close':return ret(('revtoken',0,0,'term'))if p==1 else ret(NO)
        if mode=='term':return ret(('revtoken',0,0,'stroke'))if p==5 else ret(NO)
        if p==4:return ret(('revtoken',0,0,'stroke'))
        if p==3:return ret(('flipSeek',3))
        return ret(NO)
    if k=='flipSeek':
        n=z[1];M[1]=2;return ret(('flipWrite',)if n==1 else ('flipSeek',n-1))
    if k=='flipWrite':
        W[1]=0;M[1]=0;return ret(('flipBack',))
    if k=='flipBack':
        if v==2:out=2;return ret(('round',))
        M[1]=0;return ret(z)
    raise ValueError(z)
class Wrapper:
    def __init__(self,source):
        """source object with START symbolic value, step(z,a,w,v) ->
        symbolic destination / literal actions; scratch reset, query head
        restored left marker, no output on source decision terminal."""
        self.source=source
        self.states=[START];self.ids={START:0};self.dst=array('I');self.act=bytearray()
        for z in self.states:
            # QueryKernel ignores original input symbol a. Cache its 9
            # work-symbol transitions; replicate actual rows in scan order.
            cached=[self.step(z,0,w,v)for w,v in product(range(3),range(3))] if z[0]=='call' else None
            for a,w,v in product(range(4),range(3),range(3)):
                d,actions=cached[3*w+v] if cached is not None else self.step(z,a,w,v)
                if isinstance(d,str):i=0xFFFFFFFF if d==YES else 0xFFFFFFFE
                else:
                    if d not in self.ids:self.ids[d]=len(self.states);self.states.append(d)
                    i=self.ids[d]
                self.dst.append(i);self.act.extend(actions)
        self.q=len(self.states)
        for i,d in enumerate(self.dst):
            if d>=0xFFFFFFFE:self.dst[i]=self.q+int(d==0xFFFFFFFE)
    def step(self,z,a,w,v):
        if z==('call_start',):return ('call',self.source.START),(w,v,1,1,1,0)
        if z[0]=='call':
            d,actions=self.source.step(z[1],a,w,v);assert actions[5]==0
            if d==YES:return ('round',),tuple(actions[:5])+(1,)
            if d==NO:return ('flipStart',),tuple(actions)
            return ('call',d),tuple(actions)
        return local(z,a,w,v)
    def row(self,s,a,w):
        i=N.scan_index(s,a,w);return N.Row(self.dst[i],tuple(self.act[6*i:6*i+6]))
    def code(self):
        rows=(N.Row(d,tuple(self.act[6*i:6*i+6]))for i,d in enumerate(self.dst))
        # historical serialize requires rows list; avoid duplicate allocation
        q=self.q
        return (1,)*q+(0,)+tuple(b for r in rows for b in (N.bits(r.dest,N.width(q))+tuple(x for a in r.actions for x in N.bits(a,2))))+(1,)
    def digest(self):
        q=self.q;h=hashlib.sha256();h.update(b'\x01'*q+b'\x00');dc={};ac={}
        for i,d in enumerate(self.dst):
            a=tuple(self.act[6*i:6*i+6])
            if d not in dc:dc[d]=bytes(N.bits(d,N.width(q)))
            if a not in ac:ac[a]=bytes(x for t in a for x in N.bits(t,2))
            h.update(dc[d]);h.update(ac[a])
        h.update(b'\x01')
        return q+2+len(self.dst)*(N.width(q)+12),h.hexdigest()
