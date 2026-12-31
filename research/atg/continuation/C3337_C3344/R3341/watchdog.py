"""Actual blank-init five-tape fixed-degree watchdog around a fixed
two-work native source. Ignores append-only source output actions;
source sign and YES soundness are separate source obligations."""
from pathlib import Path
from itertools import product
from array import array
import sys,hashlib
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C1201'))
import native_wrapper1130 as N
YES,NO='YES','NO'
START=('start',)
class Wrapper:
    def __init__(self,h,p,active=2):
        assert h>=1 and 1<=active<=4;self.h=h;self.sq,self.src=p;self.active=active
        S=[START];seen={START}
        scans=list(product(range(4),product(range(3),repeat=5)))
        for st in S:
            for a,w in scans:
                dest,_=self.sym(st,a,w)
                if isinstance(dest,tuple)and dest not in seen:S.append(dest);seen.add(dest)
        self.states=S;self.q=len(S);ids={s:i for i,s in enumerate(S)}
        self.dst=array('H');self.act=bytearray()
        hs=hashlib.sha256();hs.update(b'\x01'*self.q+b'\0')
        width=N.width(self.q);dc={};ac={}
        for st in S:
            for a,w in scans:
                des,acts=self.sym(st,a,w)
                dest=self.q if des==YES else self.q+1 if des==NO else ids[des]
                self.dst.append(dest);self.act.extend(acts)
                if dest not in dc:dc[dest]=bytes(N.bits(dest,width))
                if acts not in ac:ac[acts]=bytes(y for v in acts for y in N.bits(v,2))
                hs.update(dc[dest]);hs.update(ac[acts])
        hs.update(b'\x01');self.digest=hs.hexdigest()
    def row(self,s,a,w):
        j=N.scan_index(s,a,w)
        return N.Row(self.dst[j],tuple(self.act[11*j:11*j+11]))
    def literal(self):
        return N.serialize([N.Row(v,tuple(self.act[11*j:11*j+11]))for j,v in enumerate(self.dst)],self.q,5)
    def sym(self,st,a,w):
        k=st[0];W=list(w);M=[1]*5;im=1
        def ret(s):return s,tuple(W)+(im,)+tuple(M)
        if k=='start':W[2]=2;M[2]=2;return ret(('init1',))
        if k=='init1':W[2]=1;M[2]=2;return ret(('init2',))
        if k=='init2':W[2]=1;M[2]=2;im=2;return ret(('measure',))
        if k=='measure':
            if a==3:W[2]=2;M[2]=0;im=0;return ret(('rewinput',))
            W[2]=1;M[2]=2;im=2;return ret(st)
        if k=='rewinput':
            if a==0:return ret(('rewmult',))
            im=0;return ret(st)
        if k=='rewmult':
            if w[2]==2:M[2]=2;return ret(('acc0',))
            M[2]=0;return ret(st)
        if k=='acc0':W[3]=2;M[3]=2;return ret(('acc1',))
        if k=='acc1':W[3]=1;M[3]=2;return ret(('acc2',))
        if k=='acc2':W[3]=2;M[3]=0;return ret(('prep',1))
        if k in ('prep','outer','copy','mback','erase','dback'):
            r=st[1];s=3 if r%2 else 4;z=7-s
            if k=='prep':W[z]=2;M[z]=2;return ret(('outer',r))
            if k=='outer':
                if w[s]==2:
                    W[s]=0;M[s]=0;W[z]=2;return ret(('erase',r))
                return ret(('copy',r))
            if k=='copy':
                if w[2]==2:M[2]=0;return ret(('mback',r))
                W[z]=1;M[z]=2;M[2]=2;return ret(st)
            if k=='mback':
                if w[2]==2:M[2]=2;M[s]=2;return ret(('outer',r))
                M[2]=0;return ret(st)
            if k=='erase':
                if w[s]==2:W[s]=0;return ret(('dback',r))
                W[s]=0;M[s]=0;return ret(st)
            if k=='dback':
                M[z]=0;return ret(('dret',r))
        if k=='dret':
            r=st[1];z=4 if r%2 else 3
            if w[z]!=2:M[z]=0;return ret(st)
            M[z]=2
            if r<self.h:return ret(('prep',r+1))
            return ret(('copycap0',))if z==3 else ret(('clearM',))
        if k=='copycap0':W[4]=2;M[4]=2;return ret(('copycap',))
        if k=='copycap':
            if w[3]==2:W[3]=0;M[3]=0;W[4]=2;return ret(('erase3',))
            W[4]=1;M[4]=2;M[3]=2;return ret(st)
        if k=='erase3':
            if w[3]==2:W[3]=0;return ret(('capright',))
            W[3]=0;M[3]=0;return ret(st)
        if k=='capright':M[4]=0;return ret(('capback',))
        if k=='capback':
            if w[4]==2:M[4]=2;return ret(('clearM',))
            M[4]=0;return ret(st)
        if k=='clearM':
            if w[2]==2:W[2]=0;M[2]=0;return ret(('clearback',))
            W[2]=0;M[2]=2;return ret(st)
        if k=='clearback':
            if w[2]==2:W[2]=0;return ret(('sim',0))
            M[2]=0;return ret(st)
        if k in ('sim','freeze'):
            if w[4]==2:
                sign=st[1] if k=='freeze'else False
                M[4]=0;M[:4]=[0]*4;im=0
                return ret(('reset',sign))
            W[4]=0;M[4]=2
            if k=='freeze':return ret(st)
            K=self.active
            rr=self.src[N.scan_index(st[1],a,w[:K])]
            x=rr.actions
            W[:K]=x[:K];im=x[K];M[:K]=x[K+1:2*K+1]
            return ret(('sim',rr.dest) if rr.dest<self.sq else ('freeze',rr.dest==self.sq))
        sign=st[1]
        if k=='reset':
            if w[4]==2:
                W[:4]=[0]*4;M[:4]=[2]*4;M[4]=2
                return ret(('wipe',sign))
            M[:4]=[0]*4;M[4]=0;im=0;return ret(st)
        if k=='wipe':
            W[:4]=[0]*4
            if w[4]==2:
                W[4]=0;M[:4]=[0]*4;M[4]=0;return ret(('back',sign))
            M[:4]=[2]*4;M[4]=2;return ret(st)
        assert k=='back'
        if w[4]==2:W[4]=0;return ret(YES if sign else NO)
        M[:4]=[0]*4;M[4]=0;return ret(st)

def time_formula(n,h):
    m=n+2;B=m**h
    prep=2*n+m+9 + sum(m**i*(3*m+4)+5 for i in range(h))
    if h%2==0:prep+=3*B+5
    prep+=2*m+2
    return prep,prep+4*B+4

# fixed source fixture: write and move physically; branch on first raw bit.
def source(loop_yes=False):
    q=3;rows=[]
    for s in range(q):
        for a,w in product(range(4),product(range(3),repeat=2)):
            if s==0:des=1;im=2
            elif s==1:des=q if a==1 and not loop_yes else q+1 if a==3 else 2;im=1
            else:des=2;im=1
            rows.append(N.Row(des,(1,2,im,2,2,1 if s==1 else 0)))
    return N.parse(N.serialize(rows,q,2),2)

# Four-active finite table interface (not historical standalone 4-tape code).
def source4():
    q=3;rows=[]
    for s in range(q):
        for a,w in product(range(4),product(range(3),repeat=4)):
            if s==0:des=1;im=2
            elif s==1:des=q if a==1 else q+1 if a==3 else 2;im=1
            else:des=2;im=1
            rows.append(N.Row(des,(1,2,1,2,im,2,2,2,2)))
    return q,tuple(rows)
