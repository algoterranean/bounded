"""Native historical padding/clock interface used by the receipt-transfer theorem.
Actual 2-work P_a copies a legal raw formula (including empty clauses),
appends exactly a tautologies, and invokes the real D3340 query kernel.
A five-work wrapper prepares cap B^h, B=n+24a+2, from blank tapes.
No external SAT or host simulation while executing materialized rows."""
from pathlib import Path
from array import array
from itertools import product
import hashlib,sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3337_C3344/D3340'),str(R/'C3337_C3344/R3341')]
from query_kernel import QueryKernel,START as KSTART,N
from watchdog import Wrapper
YES,NO=N.YES,N.NO
TAUT=tuple(x for tok in (0,2,4,5,3,4,5,1) for x in N.bits(tok,3))
assert len(TAUT)==24 and N.raw_verify(TAUT,(0,)) and N.raw_verify(TAUT,(1,))
SCANS2=list(product(range(4),range(3),range(3)))
SCANS5=list(product(range(4),product(range(3),repeat=5)))
def grammar_step(mode,t):
    if mode=='out':return 'in' if t==0 else None
    if mode=='in':return 'out' if t==1 else 'first' if t in (2,3) else None
    if mode=='first':return 'stroke' if t==4 else None
    if mode=='stroke':return 'stroke' if t==4 else 'in' if t==5 else None
    raise AssertionError(mode)
def legal(F):
    if len(F)%3:return False
    mode='out'
    for i in range(0,len(F),3):
        mode=grammar_step(mode,4*F[i]+2*F[i+1]+F[i+2])
        if mode is None:return False
    return mode=='out'
def padded(F,a):
    return tuple(F)+TAUT*a if legal(F) else None
class PadQuery:
    def __init__(self,E,a):
        assert a>=0;self.pad=a;self.kernel=QueryKernel(E)
        S=[('start',)];ids={S[0]:0}
        dst=[];act=bytearray()
        for st in S:
            # kernel ignores original a, but row table remains full.
            for i,w,v in SCANS2:
                d,x=self.sym(st,i,w,v)
                if isinstance(d,tuple):
                    if d not in ids:ids[d]=len(S);S.append(d)
                    dst.append(ids[d])
                else:dst.append(-1 if d==YES else -2)
                act.extend(x)
        self.states=S;self.q=len(S);self.act=act;self.dst=array('I',(x if x>=0 else self.q+(x==-2)for x in dst))
    def sym(self,st,i,w,v):
        k=st[0]
        def ret(d,write=v,im=1,m1=1):
            return d,(w,write,im,1,m1,0)
        if k=='start':
            return ret(('read','out',0,0),2,2,2)
        if k=='read':
            _,mode,nb,value=st
            if i==3:
                if mode!='out' or nb!=0:return ret(NO)
                return ret(('append',0))
            if i not in (1,2):return ret(NO)
            bit=i-1;nb+=1;value=2*value+bit
            if nb==3:
                mode=grammar_step(mode,value);nb=value=0
                if mode is None:return ret(NO)
            return ret(('read',mode,nb,value),bit,2,2)
        if k=='append':
            j=st[1]
            if j==24*self.pad:return ret(('rew',),2,1,0)
            return ret(('append',j+1),TAUT[j%24],1,2)
        if k=='rew':return ret(('query',KSTART)) if v==2 else ret(st,m1=0)
        assert k=='query'
        d,x=self.kernel.step(st[1],i,w,v)
        return (('query',d) if isinstance(d,tuple) else d),x
    def row(self,z,i,w):
        j=N.scan_index(z,i,w)
        return N.Row(self.dst[j],tuple(self.act[6*j:6*j+6]))
    def literal(self):
        return N.serialize([self.row(z,i,(w,v))for z in range(self.q)for i,w,v in SCANS2],self.q,2)

class PaddedWatchdog:
    """Actual combined five-work controller. R3341 prelude with extra
    initial unary slots, then exact source two-work simulation/cleanup.
    Compact materialized native table, wide state IDs."""
    def __init__(self,source,h):
        self.pad=source.pad;self.h=h;self.active=2
        self.sq=source.q
        # R wrapper row selection only indexes this actual materialized source.
        self.src=[source.row(s,i,(w,v))for s in range(source.q)for i,w,v in SCANS2]
        S=[('start',)];seen={S[0]:0}
        for st in S:
            for i,w in SCANS5:
                d,_=self.sym(st,i,w)
                if isinstance(d,tuple)and d not in seen:seen[d]=len(S);S.append(d)
        self.states=S;self.q=len(S);self.dst=array('I');self.act=bytearray()
        hasher=hashlib.sha256();hasher.update(b'\x01'*self.q+b'\0')
        width=N.width(self.q);dc={};ac={}
        for st in S:
            for i,w in SCANS5:
                d,x=self.sym(st,i,w)
                y=self.q if d==YES else self.q+1 if d==NO else seen[d]
                self.dst.append(y);self.act.extend(x)
                if y not in dc:dc[y]=bytes(N.bits(y,width))
                if x not in ac:ac[x]=bytes(z for t in x for z in N.bits(t,2))
                hasher.update(dc[y]);hasher.update(ac[x])
        hasher.update(b'\x01');self.digest=hasher.hexdigest()
        self.nbits=self.q+2+len(self.dst)*(width+22)
    def sym(self,st,i,w):
        if st[0]=='start' or st[0]=='pad_init':
            W=list(w);M=[1]*5;im=1
            if st[0]=='start':W[2]=2;M[2]=2;d=('pad_init',0)
            else:
                j=st[1];W[2]=1;M[2]=2
                if j+1<24*self.pad+2:d=('pad_init',j+1)
                else:d=('measure',);im=2
            return d,tuple(W)+(im,)+tuple(M)
        # Exact R3341 native finite control; unary base is already enlarged.
        return Wrapper.sym(self,st,i,w)
    def row(self,z,i,w):
        j=N.scan_index(z,i,w)
        return N.Row(self.dst[j],tuple(self.act[11*j:11*j+11]))
def time_formula(n,a,h):
    p=24*a;m=n+p+2;B=m**h
    prep=2*n+p+m+9+sum(m**i*(3*m+4)+5 for i in range(h))
    if h%2==0:prep+=3*B+5
    prep+=2*m+2
    return prep,prep+4*B+4

def source_fixture(mode):
    # q1: immediate fixed sign, or live forever. Tests do not claim
    # source is globally SAT correct. Another q1 source scans input right,
    # then terminal sign; tests actual virtual read uses padded raw.
    q=1;rows=[]
    for i,w in SCANS5:
        if mode=='yes':d=q;im=1
        elif mode=='no':d=q+1;im=1
        elif mode=='scan':d=q if i==3 else 0;im=2
        else:d=0;im=1
        rows.append(N.Row(d,(0,)*5+(im,)+(1,)*5))
    return N.serialize(rows,q,5)

def control_pad(P,F,mode):
    Q=padded(F,P.pad)
    M=N.Machine(F,2,P.q,P.row)
    while M.s<P.q and P.states[M.s]!=('query',KSTART):M.step()
    if Q is None:
        assert M.s==P.q+1
        return ('malformed',M.t)
    assert M.s<P.q and M.head[1]==0
    assert tuple(M.tapes[1][j] for j in range(len(Q)+2))==(2,)+Q+(2,)
    old=M.t
    M.run(old+max(1000,1000*(len(Q)+3)**2))
    if mode=='live':assert M.s<P.q
    else:
        assert M.s==P.q+(mode=='no')
        assert not any(M.tapes[0].values())and M.head[0]==M.head[1]==0
    return (mode,old,M.t)
def control_watch(C,F,expect):
    m=N.Machine(F,5,C.q,C.row)
    prep,t=time_formula(len(F),C.pad,C.h)
    m.run(prep)
    assert C.states[m.s]==('sim',0) and m.h==0 and m.head==[0,0,0,0,1]
    B=(len(F)+24*C.pad+2)**C.h
    assert m.tapes[4].get(0)==2 and m.tapes[4].get(B+1)==2
    assert all(m.tapes[4].get(j)==1 for j in range(1,B+1))
    m.run(t)
    assert m.t==t and m.s==C.q+(not expect)
    assert m.h==0 and m.head==[0]*5 and all(not any(x.values())for x in m.tapes)
    return prep,t
