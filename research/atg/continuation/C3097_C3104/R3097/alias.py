"""Exact fixed-tautology-prefix canonicalizer, genuine witness transport,
and finite native strip-header controller. No SAT oracle."""
from collections import deque

def setup(N,P):
    global H0,H1,RAW,parse
    H0=tuple(N.encode_formula([[(0,True),(0,False)]]))
    H1=tuple(N.encode_formula([[(0,False),(0,True)]]))
    assert len(H0)==len(H1) and H0!=H1
    RAW=N.raw_verify
    parse=lambda F:P.parse_raw(tuple(F)+(1,))

def alias(core,headers):
    return tuple(bit for b in headers for bit in (H1 if b else H0))+tuple(core)
def key(F):
    F=tuple(F);hlen=len(H0);i=0
    while F[i:i+hlen] in (H0,H1):i+=hlen
    return F[i:],i//hlen
def width(F):
    try:p=parse(tuple(F))
    except ValueError:return None
    if p is None:return None
    return max((abs(l) for c in p for l in c),default=0)
def project(F,w):
    F=tuple(F);w=tuple(w);assert RAW(F,w)
    c,k=key(F);n=width(c);assert n is not None
    z=w[:n];assert RAW(c,z);return z
def lift(F,z):
    F=tuple(F);z=tuple(z);c,k=key(F);assert RAW(c,z)
    n=width(F);assert n is not None and n==max(len(z),int(k>0))
    w=z+(0,)*(n-len(z));assert RAW(F,w);return w

START=('start',);HANDOFF=('handoff',);BAD=('bad',)
def actions(raw=1,write=None,move=1):return raw,write,move
def emit(bits,done):return ('emit',tuple(bits),done) if bits else done
def step(s,a,w):
    op=s[0]
    if op=='start':
        if a!=0 or w!=0:return BAD,actions()
        return ('match',()),actions(raw=2,move=2)
    if op=='match':
        p=s[1]
        if a in (1,2):
            p=p+(a-1,)
            if p in (H0,H1):return ('match',()),actions(raw=2)
            if H0[:len(p)]==p or H1[:len(p)]==p:
                return ('match',p),actions(raw=2)
            return emit(p,('copy',)),actions(raw=2)
        if a==3:return emit(p,('left',)),actions()
        return BAD,actions()
    if op=='emit':
        b,done=s[1:]
        if w!=0:return BAD,actions()
        return emit(b[1:],done),actions(write=1+b[0],move=2)
    if op=='copy':
        if w!=0:return BAD,actions()
        if a in (1,2):return s,actions(raw=2,write=a,move=2)
        if a==3:return ('left',),actions()
        return BAD,actions()
    if op=='left':
        if a!=3:return BAD,actions()
        return ('back',),actions(move=0)
    if op=='back':
        if a!=3:return BAD,actions()
        if w==0:return HANDOFF,actions(move=2)
        return s,actions(move=0)
    return BAD,actions()
def states():
    ss=[START];idx={START:0};todo=deque(ss)
    while todo:
        s=todo.popleft()
        for a in range(4):
            for w in range(3):
                t,_=step(s,a,w)
                if t not in (HANDOFF,BAD) and t not in idx:
                    idx[t]=len(ss);ss.append(t);todo.append(t)
    return ss,idx
def put_native(N,rows,q,ss,idx,handoff):
    for s in ss:
        for a in range(4):
            for w in range(3):
                t,(rm,wr,mv)=step(s,a,w)
                dest=handoff if t==HANDOFF else q+1 if t==BAD else idx[t]
                writes=(w if wr is None else wr,0,0,0,0)
                moves=(rm,mv,1,1,1,1)
                rows[N.scan_index(idx[s],a,(w,0,0,0,0))]=N.Row(dest,writes+moves)
