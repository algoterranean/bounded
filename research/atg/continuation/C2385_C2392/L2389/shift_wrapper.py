"""Actual literal five-tape unary-name shift wrapper over D1994 backend.
New finite-state lexer copies each token; duplicate first stroke of each name.
No host lexical transformation during emitted literal runtime.
"""
from pathlib import Path
import sys,itertools
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C1993_C2000/D1994'))
from virtual_wrapper import Compiler,N,YES,NO,SCANS
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
P=Q.P
def tok(x):return tuple(N.bits(x,3))
def transition(mode,t):
    if mode==0 and t==0:return 1,False
    if mode==1 and t==1:return 0,False
    if mode==1 and t in (2,3):return 2,False
    if mode==2 and t==4:return 3,True
    if mode==3 and t==4:return 3,False
    if mode==3 and t==5:return 1,False
    return None
def shift(raw):
    """Independent ordinary FP map and witness width."""
    if len(raw)%3:return None
    mode=0;out=[];width=strokes=0
    for j in range(0,len(raw),3):
        t=sum(b<<(2-k) for k,b in enumerate(raw[j:j+3]))
        ans=transition(mode,t)
        if ans is None:return None
        new,extra=ans
        if t==4:strokes=1 if mode==2 else strokes+1
        if t==5:width=max(width,strokes)
        out.extend(tok(t))
        if extra:out.extend(tok(4))
        mode=new
    return (tuple(out),width) if mode==0 else None

def forward(F,w):
    ans=shift(tuple(Q.unmark(F)))
    if ans is None or not Q.val(F,w):return bytearray()
    _,v=ans
    return Q.mark((0,)+tuple(Q.unmark(w))) if v else w
def backward(F,K,w):
    ans=shift(tuple(Q.unmark(F)));assert ans is not None and Q.val(K,w)
    _,v=ans
    return Q.mark(tuple(Q.unmark(w))[1:]) if v else w

class Shift(Compiler):
    def row(self,st,a,w):
        tag,*v=st
        wr=list(w);ms=[1]*5;im=1
        def ret(nxt,write=None,move=None,inputmove=1):
            if write:
                for j,x in write:wr[j]=x
            if move:
                for j,x in move:ms[j]=x
            return nxt,tuple(wr)+(inputmove,)+tuple(ms)
        if tag=='left2':return ret(('copy',0,0,0),((0,1),),((0,2),),2)
        if tag=='copy':
            mode,k,z=v
            if a==3:return ret(('right1',)) if mode==k==0 else ret(NO)
            if a not in (1,2):return ret(NO)
            z=z*2+a-1;k+=1
            if k<3:return ret(('copy',mode,k,z),inputmove=2)
            ans=transition(mode,z)
            if ans is None:return ret(NO)
            new,extra=ans;buf=tok(z)+(tok(4) if extra else ())
            return ret(('suf1',new,buf,0),inputmove=2)
        if tag=='suf1':
            mode,buf,i=v
            if i==len(buf):return ret(('copy',mode,0,0))
            return ret(('suf2',mode,buf,i),((0,1),),((0,2),))
        if tag=='suf2':
            mode,buf,i=v
            return ret(('suf1',mode,buf,i+1),((0,1+buf[i]),),((0,2),))
        return super().row(st,a,w)

def snapshots(E,ep,F):
    q,rs=ep;M=N.Machine(tuple(Q.unmark(F)),5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    out=[P.snap(M)]
    while M.s<q:M.step();out.append(P.snap(M));assert M.t<100
    return out
def decode_rows(E,F,u,z):
    """Decode actual given original full packet, including clock."""
    rec=Q.decode(E,F,u,z);assert rec is not None
    assert Q.qcheck(E,u,F,bytearray(),z)
    T=rec.t;q=rec.q;n=rec.n;raw=rec.trace;pos=(q+2)*N.width(q)
    def take(k):
        nonlocal pos
        a=raw[pos:pos+k];pos+=k;return a
    rows=[]
    for t in range(T+1):
        s=raw[pos:pos+q+2].index(1);pos+=q+2
        h=take(n+2).index(1);hs=tuple(take(T+1).index(1) for _ in range(5));C=[]
        for _ in range(5):
            d=[]
            for x in range(T+1):
                v=P.val(take(2))
                if v:d.append((x,v))
            C.append(tuple(d))
        rows.append((t,s,h,hs,tuple(C)))
    assert pos==len(raw)-1
    return rows,rec
# backend virtual state projection independent of source lexer.
from virtual_wrapper import virtual
def replay(C,F,oldrows,oldq):
    """Actual replay from decoded supplied checkpoints, not recompute old search."""
    raw=tuple(Q.unmark(F));M=N.Machine(raw,5,C.q,C.literal_row)
    out=[P.snap(M)];j=0;cut=None
    ans=shift(raw);limit=100*(len(raw)+2+ ((len(oldrows)+1)**2 if oldrows else 0))
    while M.s<C.q:
        s=C.states[M.s]
        if s[0]=='read1':
            assert oldrows and virtual(M,s[1])==oldrows[j][1:]
            if cut is None:
                cut=M.t;wire=M.tapes[0];K=ans[0]
                assert tuple(wire.get(i,0) for i in range(2*len(K)+4))==(2,1)+sum(((1,x+1) for x in K),())+(2,2)
                assert all(not b for i,b in wire.items() if i>=2*len(K)+4)
            j+=1
        r=C.literal_row(M.s,N.read_input(raw,M.h),tuple(z.get(h,0) for z,h in zip(M.tapes,M.head)))
        expect=P.step(out[-1],r,raw);M.step()
        assert P.snap(M)==expect;out.append(expect)
        assert M.t<limit
    if oldrows:
        assert j==len(oldrows)-1
        assert virtual(M,oldq if M.s==C.q else oldq+1)==oldrows[-1][1:]
    else:assert ans is None and M.s==C.q+1 and j==0
    return out,cut
