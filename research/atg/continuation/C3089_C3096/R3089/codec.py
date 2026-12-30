"""Lossless token-run code of arbitrary historical raw bit words.
Pure independent codec plus finite native five-tape preprocessing controller."""
from collections import deque

def enc(F):
    out=[]; i=0
    while i+3<=len(F):
        t=tuple(F[i:i+3])
        if t!=(1,0,0):
            out += [0,0]+list(t); i+=3
        else:
            j=i
            while j+3<=len(F) and tuple(F[j:j+3])==(1,0,0): j+=3
            k=(j-i)//3; b=tuple(map(int,bin(k)[2:]))
            out += [0,1]+[1]*len(b)+[0]+list(b);i=j
    rem=F[i:]
    out += [1,0,len(rem)//2,len(rem)%2]+list(rem)
    return tuple(out)

def dec(C):
    out=[];i=0
    def take(n):
        nonlocal i
        if i+n>len(C):raise ValueError
        a=tuple(C[i:i+n]);i+=n;return a
    try:
        while i<len(C):
            t=take(2)
            if t==(0,0):
                b=take(3)
                if b==(1,0,0):return None
                out.extend(b)
            elif t==(0,1):
                n=0
                while take(1)==(1,):n+=1
                if n==0:return None
                b=take(n)
                if b[0]!=1:return None
                k=0
                for v in b:k=2*k+v
                out += [1,0,0]*k
            elif t==(1,0):
                a,b=take(2);r=2*a+b
                if r>2:return None
                out.extend(take(r))
                return tuple(out) if i==len(C) else None
            else:return None
    except ValueError:return None
    return None

START=('start',)
HANDOFF=('handoff',)
BAD=('bad',)

# actions: raw move, tape0 write, tape0 move, tape1 write, tape1 move.
# None write means preserve scanned symbol. Native operations 0 left,1 stay,2 right.
def act(raw=1,w0=None,m0=1,w1=None,m1=1):return (raw,w0,m0,w1,m1)
def emit(bits,done):
    return ('emit',tuple(bits),done) if bits else done
def finish_after(bits,final):
    return emit(bits,('out_left',) if final else ('read',()))
def flush(bits,final):
    return ('flush',tuple(bits),final)
def step(s,a,w0,w1):
    op=s[0]
    if op=='start':
        if a!=0 or w0 or w1:return BAD,act()
        return ('read',()),act(raw=2,m0=2,m1=2) # left blank at cell0 on both
    if op=='read':
        p=s[1]
        if a in (1,2):
            p=p+(a-1,)
            if len(p)<3:return ('read',p),act(raw=2)
            if p==(1,0,0):return ('inc',),act(raw=2)
            return flush((0,0)+p,False),act(raw=2)
        if a==3:
            r=len(p);return flush((1,0,r//2,r%2)+p,True),act()
        return BAD,act()
    if op=='inc':
        if w1==2:return s,act(w1=1,m1=2) # carry through one
        if w1 in (0,1):return ('inc_back',),act(w1=2,m1=0)
        return BAD,act()
    if op=='inc_back':
        if w1==0:return ('read',()),act(m1=2)
        return s,act(m1=0)
    if op=='flush':
        bits,final=s[1:]
        if w1==0:return finish_after(bits,final),act()
        # first emit run marker, then scan low→high digit count
        return emit((0,1),('length',bits,final)),act()
    if op=='length':
        bits,final=s[1:]
        if w0!=0:return BAD,act()
        if w1==0:return ('digits',bits,final),act(w0=1,m0=2,m1=0) # delimiter 0
        return s,act(w0=2,m0=2,m1=2) # unary length 1
    if op=='digits':
        bits,final=s[1:]
        if w0!=0:return BAD,act()
        if w1==0:return finish_after(bits,final),act(m1=2)
        return s,act(w0=w1,m0=2,w1=0,m1=0) # emit digit high→low, clear
    if op=='emit':
        bits,done=s[1:]
        if w0!=0:return BAD,act()
        return emit(bits[1:],done),act(w0=1+bits[0],m0=2)
    if op=='out_left':
        if a!=3:return BAD,act()
        return ('out_back',),act(m0=0)
    if op=='out_back':
        if a!=3:return BAD,act()
        if w0==0:return HANDOFF,act(m0=2)
        return s,act(m0=0)
    return BAD,act()

def compile_states():
    states=[START]; idx={START:0}; work=deque(states)
    while work:
        s=work.popleft()
        for a in range(4):
            for w0 in range(3):
                for w1 in range(3):
                    t,_=step(s,a,w0,w1)
                    if t not in (HANDOFF,BAD) and t not in idx:
                        idx[t]=len(states);states.append(t);work.append(t)
    return states,idx

def put_native(N,rows,q,states,idx,handoff):
    for s in states:
        for a in range(4):
            for w0 in range(3):
                for w1 in range(3):
                    t,(rm,c0,m0,c1,m1)=step(s,a,w0,w1)
                    dst=handoff if t==HANDOFF else q+1 if t==BAD else idx[t]
                    w=(w0,w1,0,0,0)
                    writes=(w0 if c0 is None else c0,w1 if c1 is None else c1,0,0,0)
                    moves=(rm,m0,m1,1,1,1)
                    rows[N.scan_index(idx[s],a,w)]=N.Row(dst,writes+moves)
