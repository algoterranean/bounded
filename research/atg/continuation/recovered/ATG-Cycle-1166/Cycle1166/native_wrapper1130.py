"""Physical table compiler for the exact PaperI.Native five-tape decision
machine. The source machine has two work tapes and a write-only bit output.
Each compiled row is a concrete finite-state transition; no source
interpreter or host arithmetic executes during the native run."""
from itertools import product
from functools import lru_cache
from dataclasses import dataclass
import random

SCAN_S=36; SCAN_D=972
# native states q and q+1 are terminal yes and no respectively.
YES='YES'; NO='NO'
@dataclass(frozen=True)
class Row:
    dest: int
    actions: tuple

def scan_index(s,a,w):
    k=0
    for x in w:k=3*k+x
    return (4*s+a)*3**len(w)+k

def width(q):return (q+1).bit_length()
def bits(x,k):return tuple((x>>i)&1 for i in reversed(range(k)))
def serialize(rows,q,k):
    f=6 if k==2 else 11
    assert q>0 and len(rows)==q*4*3**k
    return (1,)*q+(0,)+tuple(b for r in rows for b in
       (bits(r.dest,width(q))+tuple(z for a in r.actions for z in bits(a,2))))+(1,)

def parse(E,k):
    if not E or E[-1]!=1:return None
    raw=E[:-1]
    try:q=raw.index(0)
    except ValueError:return None
    f=6 if k==2 else 11
    R=width(q)+2*f; N=q*4*3**k
    if q<=0 or len(raw)!=q+1+N*R:return None
    def value(a):
        x=0
        for b in a:x=2*x+b
        return x
    rs=[]
    for i in range(N):
        row=raw[q+1+i*R:q+1+(i+1)*R]
        dest=value(row[:width(q)])
        act=tuple(value(row[width(q)+2*j:width(q)+2*j+2]) for j in range(f))
        if dest>q+1 or any(a>=3 for a in act):return None
        rs.append(Row(dest,act))
    return q,tuple(rs)

def read_input(F,h):
    return 0 if h==0 else (F[h-1]+1 if h<=len(F) else 3)
def move(h,a):return max(0,h+a-1)

class Machine:
    def __init__(self,F,k,q,transition):
        self.F=F;self.k=k;self.q=q;self.transition=transition
        self.s=0;self.h=0;self.head=[0]*k;self.tapes=[{} for _ in range(k)]
        self.out=[];self.t=0
    def step(self):
        if self.s>=self.q:return
        a=read_input(self.F,self.h)
        w=tuple(t.get(h,0) for t,h in zip(self.tapes,self.head))
        r=self.transition(self.s,a,w)
        xs=r.actions;K=self.k
        assert len(xs)==(6 if K==2 else 11) and 0<=r.dest<=self.q+1
        assert all(0<=x<3 for x in xs)
        self.s=r.dest
        for j in range(K):
            self.tapes[j][self.head[j]]=xs[j]
            self.head[j]=move(self.head[j],xs[K+1+j])
        self.h=min(len(self.F)+1,move(self.h,xs[K]))
        if K==2 and xs[5]:self.out.append(int(xs[5]==2))
        self.t+=1
    def run(self,limit):
        while self.s<self.q and self.t<limit:self.step()
        return self.s

def clock_state(i,p):return 2+5*i+p
def clock_phase(i,p,a,w,v):
    # tuple dest,input move,write source,move source,write dest,move dest
    st=lambda p:clock_state(i,p)
    if p==0:
        return (st(0),1,w,2,1,2) if w==1 else (st(2 if a==3 else 1),1,w,0,v,1)
    if p==1:
        return (st(0),2,w,2,v,1) if w==2 else (st(1),1,w,0,v,1)
    if p==2:
        return (st(3),1,w,2,v,1) if w==2 else (st(2),1,0,0,v,1)
    if p==3:
        return (st(4),1,w,1,v,2) if v==2 else (st(3),1,w,1,v,0)
    return (clock_state(i+1,0),1,w,1,v,1) if a==0 else (st(4),0,w,1,v,1)
def clock_action(s,a,w,v):
    if s==0:return (1,1,2,2,2,2)
    if s==1:return (2,1,1,1,v,1)
    i,p=divmod(s-2,5)
    if i%2==0:return clock_phase(i,p,a,w,v)
    d,im,ws,ms,wd,md=clock_phase(i,p,a,v,w)
    return d,im,wd,md,ws,ms

# Verifier states encode a small finite set of mode/sign/hit/cap/nonempty
# flags. In token mode the (len,prefix) pair stores 0,1,2 input bits.
def tok(mode,sg=0,hit=0,cap=0,seen=0,k=0,val=0):
    return ('tok',mode,sg,hit,cap,seen,k,val)
def rewind(sg,hit,cap,seen):return ('rew',sg,hit,cap,seen)
def capcheck(hit,cap,seen):return ('cap',hit,cap,seen)
# returns symbolic destination,input action,output write or None,output move
def verify_step(st,a,o):
    tag=st[0]
    if tag=='seal':return ('left',),1,2,0
    if tag=='left':
        return (('inleft',),1,None,1) if o==2 else (st,1,None,0)
    if tag=='inleft':
        return (tok('outside'),2,None,1) if a==0 else (st,0,None,1)
    if tag=='empty':return (YES if o==2 else NO),1,None,1
    if tag=='rew':
        _,sg,hit,cap,seen=st
        return (tok('inside',hit=hit,cap=cap,seen=seen),1,None,1) if o==2 else (st,1,None,0)
    if tag=='cap':
        _,hit,cap,seen=st
        return rewind(0,hit,int(cap or o==2),seen),1,None,0
    assert tag=='tok'
    _,mode,sg,hit,cap,seen,k,val=st
    if a==0:return NO,1,None,1
    if a==3:
        if k or mode!='outside':return NO,1,None,1
        if not seen:return ('empty',),1,None,2
        return (YES if cap else NO),1,None,1
    val=2*val+(a-1);k+=1
    if k<3:return tok(mode,sg,hit,cap,seen,k,val),2,None,1
    t=val
    if mode=='outside':
        return (tok('inside',cap=cap,seen=1),2,None,1) if t==0 else (NO,1,None,1)
    if mode=='inside':
        if t==1:return (tok('outside',cap=cap,seen=seen),2,None,1) if hit else (NO,1,None,1)
        if t in (2,3):return tok('first',int(t==2),hit,cap,seen),2,None,1
        return NO,1,None,1
    if mode=='first':
        return (tok('stroke',sg,hit,cap,seen),2,None,2) if t==4 and o==2 else (NO,1,None,1)
    assert mode=='stroke'
    if t==4:
        return (tok('stroke',sg,hit,cap,seen),2,None,2) if o!=2 else (NO,1,None,1)
    if t==5 and o!=2:return capcheck(int(hit or o==sg),cap,seen),2,None,2
    return NO,1,None,1

# enumerate all verifier states reachable in the finite transition graph
# (even on impossible scan symbols); insertion order deterministic.
@lru_cache(None)
def verifier_states():
    out=[('seal',)];seen=set(out)
    for s in out:
        for a,o in product(range(4),range(3)):
            d,*_=verify_step(s,a,o)
            if isinstance(d,tuple) and d not in seen:
                seen.add(d);out.append(d)
    return tuple(out)

class Wrapper:
    def __init__(self,E,s):
        self.s=s;self.parsed=parse(E,2)
        if self.parsed is None:self.q=1;return
        self.sq,self.srows=self.parsed
        self.clockQ=clock_state(s,0)
        self.voff=self.clockQ+self.sq
        self.vstates=verifier_states()
        self.vindex={v:i for i,v in enumerate(self.vstates)}
        self.q=self.voff+len(self.vstates)
    def row(self,z,a,w):
        if self.parsed is None:return Row(self.q+1,tuple(w)+(1,)*6)
        A,B,O,D,E=w
        writes=list(w);moves=[1]*5;im=1
        if z<self.clockQ:
            d,im,wd,md,we,me=clock_action(z,a,D,E)
            assert d<=self.clockQ
            writes[3],moves[3],writes[4],moves[4]=wd,md,we,me
            if z==0:writes[2],moves[2]=2,2
        elif z<self.voff:
            r=z-self.clockQ;active=3+self.s%2
            if w[active]!=1:d=self.q+1
            else:
                row=self.srows[scan_index(r,a,(A,B))]
                x=row.actions
                writes[0],writes[1],im,moves[0],moves[1]=x[:5]
                if x[5]:
                    writes[2],moves[2]=x[5]-1,2
                moves[active]=2
                d=self.clockQ+row.dest if row.dest<self.sq else (self.voff if row.dest==self.sq else self.q+1)
        else:
            st=self.vstates[z-self.voff]
            target,im,ow,om=verify_step(st,a,O)
            if ow is not None:writes[2]=ow
            moves[2]=om
            d=self.q if target==YES else self.q+1 if target==NO else self.voff+self.vindex[target]
        return Row(d,tuple(writes)+(im,)+tuple(moves))
    def table(self):
        return tuple(self.row(z,a,w) for z in range(self.q)
                     for a in range(4) for w in product(range(3),repeat=5))

def raw_verify(F,O):
    # independent C1129 source-literal raw grammar relation, not the wrapper.
    if not F:return not O
    if len(F)%3:return False
    ts=[4*F[i]+2*F[i+1]+F[i+2] for i in range(0,len(F),3)]
    i=0;mx=-1
    while i<len(ts):
        if ts[i]!=0:return False
        i+=1;hit=False
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return False
            sign=ts[i]==2;i+=1;start=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==start or i>=len(ts) or ts[i]!=5:return False
            name=i-start-1
            if name>=len(O):return False
            mx=max(mx,name);hit=hit or O[name]==sign
            i+=1
        if i>=len(ts) or not hit:return False
        i+=1
    return mx+1==len(O)

def encode_formula(f):
    ts=[]
    for c in f:
        ts.append(0)
        for n,p in c:ts.extend([2 if p else 3]+[4]*(n+1)+[5])
        ts.append(1)
    return tuple(b for t in ts for b in bits(t,3))

def constant_output(out,accept=True):
    q=max(1,len(out))
    rows=[]
    for z in range(q):
        d=q if accept else q+1
        if z+1<q:d=z+1
        act=0 if not out else 1+out[z]
        rows.extend([Row(d,(0,0,1,1,1,act))]*SCAN_S)
    return serialize(rows,q,2)

def run_source(E,F,s):
    p=parse(E,2)
    if p is None:return False,()
    q,rs=p
    M=Machine(F,2,q,lambda z,a,w:rs[scan_index(z,a,w)])
    M.run((len(F)+2)**s)
    return M.s==q,tuple(M.out)

def run_wrapper(E,F,s,full_table=False):
    W=Wrapper(E,s)
    if full_table:
        table=W.table();encoded=serialize(table,W.q,5)
        p=parse(encoded,5);assert p==(W.q,table)
        tr=lambda z,a,w:table[scan_index(z,a,w)]
    else:tr=W.row
    M=Machine(F,5,W.q,tr);b=len(F)+2;T=b**s
    # actual linear bound, stronger than paper's generous fixed power.
    limit=(7*s+8)*T+8*b+100
    M.run(limit)
    assert M.s>=W.q,(M.t,limit,M.s)
    return M.s==W.q,M.t

if __name__=='__main__':
    rng=random.Random(1130)
    counts=dict(verifier_direct=0,wrapper=0,clock=0,serialized_rows=0,malformed=0,inclusive_boundary=0)
    # Test fixed verifier starting from sealed candidate, independent of search.
    VS=verifier_states();vi={v:i for i,v in enumerate(VS)};Q=len(VS)
    def vrow(z,a,w):
        d,im,ow,om=verify_step(VS[z],a,w[2]);writes=list(w)
        if ow is not None:writes[2]=ow
        ix=Q if d==YES else Q+1 if d==NO else vi[d]
        return Row(ix,tuple(writes)+(im,1,1,om,1,1))
    fs=[(),encode_formula([[]]),encode_formula([[(0,1)]]),
        encode_formula([[(0,0),(1,1)],[(1,0),(0,1)]]),
        encode_formula([[(2,0),(2,1)]])]
    for f in fs[:]:fs.extend(f[:i]+(1-f[i],)+f[i+1:] for i in range(len(f)))
    fs.extend(tuple(rng.randrange(2) for _ in range(rng.randrange(0,36))) for _ in range(70))
    for F in fs:
        for n in range(5):
            for O in product(range(2),repeat=n):
                M=Machine(F,5,Q,vrow);M.h=rng.randrange(len(F)+2)
                M.tapes[2]={0:2,**{i+1:v for i,v in enumerate(O)}}
                M.head[2]=len(O)+1
                M.run(16*(len(F)+len(O)+2)+40)
                assert M.s>=Q and (M.s==Q)==raw_verify(F,O),(F,O,M.s)
                counts['verifier_direct']+=1
    # Clock actual transition sequence, exact symbolic elapsed formula.
    for s in range(1,5):
        for n in range(10):
            F=(0,)*n;E=constant_output(())
            W=Wrapper(E,s);M=Machine(F,5,W.q,W.row)
            b=n+2;T=b**s
            elapsed=2+sum(3*b*b**i+3*b+2 for i in range(s))
            M.run(elapsed)
            assert M.s==W.clockQ and M.h==0
            D=3+s%2;E=4-s%2
            assert M.head==[0,0,1,1,1]
            assert M.tapes[D].get(0)==2 and all(M.tapes[D].get(i)==1 for i in range(1,T+1))
            assert M.tapes[D].get(T+1,0)==0 and all(v==0 for i,v in M.tapes[E].items() if i)
            counts['clock']+=1
    for s in (1,2):
        for F in fs[:13]:
            for O in ((),(0,),(1,),(0,1),(1,1),(1,0,0)):
                E=constant_output(O)
                a,o=run_source(E,F,s);b,t=run_wrapper(E,F,s)
                assert b==(a and raw_verify(F,o))
                counts['wrapper']+=1
    # Random physically legal programs, arbitrary source head/tape actions,
    # terminal labels and output actions, at both parity clock orientations.
    for _ in range(150):
        q=rng.randrange(1,5);s=rng.randrange(1,3)
        rs=tuple(Row(rng.randrange(q+2),tuple(rng.randrange(3) for _ in range(6))) for _ in range(q*36))
        E=serialize(rs,q,2);F=rng.choice(fs[:13])
        a,o=run_source(E,F,s);b,t=run_wrapper(E,F,s)
        assert b==(a and raw_verify(F,o))
        counts['wrapper']+=1
    for F in fs[:10]:
        for E in ((),(1,), (1,0,1), (0,1)):
            a,t=run_wrapper(E,F,2);assert not a
            counts['malformed']+=1
    # Exact inclusive edge: accept at source T with empty valid output;
    # a source whose acceptance needs one more step must reject.
    for s in (1,2,3):
        F=();T=2**s
        for q in (T-1,T,T+1):
            rs=tuple(Row(z+1,(0,0,1,1,1,0)) for z in range(q) for _ in range(SCAN_S))
            E=serialize(rs,q,2)
            a,o=run_source(E,F,s);b,_=run_wrapper(E,F,s)
            assert not o and a==b==(q<=T)
            counts['inclusive_boundary']+=1
    for s in (1,2):
        E=constant_output((1,));W=Wrapper(E,s);tab=W.table()
        raw=serialize(tab,W.q,5);assert parse(raw,5)==(W.q,tab)
        counts['serialized_rows']+=len(tab)
        a,t=run_wrapper(E,fs[2],s,True);assert a
    print('verifier finite states:',len(VS));print(counts)
