"""Exact finite controller product, live trimming, and actual one-hot Q labels.
Genuine prior YES selected assignment, explicitly reject malformed sources."""
from pathlib import Path
from itertools import product
from collections import deque
base=Path(__file__).resolve().parents[2]
src=(base/'C3089_C3096/A3094/controls.py').read_text()
exec(compile(src[:src.index('def core(')],'compressed3094','exec'),globals())

def delta(n,p,b):
    i,c=p
    if i==n or b not in (0,1):return None
    return (i+1,min(2,c+b)) # 2=overfull dead
def accept(n,p):return p==(n,1)
def live_states(n):
    Q=[(i,c) for i in range(n+1) for c in range(3)]
    live={p for p in Q if accept(n,p)}
    while True:
        new=live|{p for p in Q if any(delta(n,p,b) in live for b in (0,1))}
        if new==live:return live
        live=new

def product_step(n,s,b):
    p,x=s;q=delta(n,p,b)
    if q is None:return None
    return q,x|(b<<p[0])

def bfs(n,cap,trim):
    live=live_states(n);s=((0,0),0);S={s};todo=deque([s]);parent={s:None}
    while todo:
        x=todo.popleft()
        for b in (0,1):
            y=product_step(n,x,b)
            if y is None or trim and y[0] not in live:continue
            if y not in S:
                S.add(y);parent[y]=(x,b)
                if len(S)>cap:return None,parent
                todo.append(y)
    assert all(product_step(n,x,b) in S or product_step(n,x,b) is None or
               trim and product_step(n,x,b)[0] not in live for x in S for b in (0,1))
    assert all(product_step(n,e[0],e[1])==x for x,e in parent.items() if e is not None)
    return S,parent

def menu(n):
    S,_=bfs(n,n*n+2*n,True);assert S is not None
    R=sorted({x for p,x in S if accept(n,p)})
    assert R==[1<<i for i in range(n)]
    return S,R

def interpret(n,raw,sign):
    a=Q.unmark(raw) if sign else None
    if a is None or len(a)!=n:return None
    s=((0,0),0);live=live_states(n)
    for b in a:
        t=product_step(n,s,b)
        if t is None or t[0] not in live:return None
        s=t
    return s[1] if accept(n,s[0]) else None

def onehot(n):
    return N.encode_formula([[(i,True) for i in range(n)]]+
        [[(i,False),(j,False)] for i in range(n) for j in range(i+1,n)])

# Exact product cap: untrimmed dead controller trajectories still
# accumulate arbitrary output masks, but those never reach fallback.
for n in (4,9):
    S,R=menu(n);T,cert=bfs(n,64 if n==9 else 1000,False)
    assert len(S)==n*(n+1)//2+n
    if n==9:assert T is None and len(cert)==65
    else:assert T is not None
    print('controller n',n,'trimmed states',len(S),'accepted outputs',len(R),
          'untrimmed',len(T) if T is not None else 'overflow65')

# All valid onehot prior histories are ACTUAL Q packets under same
# fixed judge/raw at each width. Invalid candidate physical packets also
# produced and checked, proving explicit source guard (not relying on Q validity).
qs=badqs=hist=rawchecks=menuchecks=updates=0;maxraw=0
for m in (1,2):
    n=m+3;C=onehot(n);S,R=menu(n)
    E=code(1,True);p=N.parse(E,5)
    # fixed actual later core/header (force two distinct bits for no-menu SAT)
    coreOK=N.encode_formula([[(0,True)],[(n-1,True),(n-1,False)]])
    coreBad=N.encode_formula([[(0,True)],[(1,True)],[(n-1,True),(n-1,False)]])
    # descriptor from one real prior packet, held fixed in later generator
    a=bits(1,n);z0=packet(E,p,C,m,a,True);D=descriptor(m,z0)
    blocks=[]
    for Fcore in (coreOK,coreBad):
        B,G,W,ok=block(m,D,Fcore);F=graft(B,Fcore);maxraw=max(maxraw,len(F))
        flags=[N.raw_verify(F,G+bits(x,n)) for x in R];menuchecks+=len(flags)
        assert any(flags)==(Fcore==coreOK)
        a=[1]*n;assert N.raw_verify(F,G+a);rawchecks+=1
        assert N.raw_verify(F,W+a)==ok;rawchecks+=1
        blocks.append((F,G,W,a,ok))
    reached=set()
    for i in range(n):
        a=bits(1<<i,n);z=packet(E,p,C,m,a,True)
        assert Q.check_q(E,Q.mark(C),Q.mark([1]*m),Q.mark([]),z,p);qs+=1
        out=interpret(n,z.assignment,z.yes);assert out==1<<i and out in R
        reached.add(out);hist+=1;updates+=n
        F,G,W,known,ok=blocks[0];w=G+bits(out,n)
        hv=N.raw_verify(F,w);assert hv==(i==0);rawchecks+=1
        z2=packet(E,p,F,m,G+known,True)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(w),z2,p);qs+=1
    assert reached==set(R)
    # Invalid actual prior YES candidate with zero/multi selected assignment;
    # native trace physically genuine, Q false, controller explicitly rejects.
    for a in (bits(0,n),bits(3,n)):
        z=packet(E,p,C,m,a,True)
        assert not Q.check_q(E,Q.mark(C),Q.mark([1]*m),Q.mark([]),z,p);badqs+=1
        assert interpret(n,z.assignment,z.yes) is None
    # malformed marker/width/sign guard independently exact
    assert interpret(n,[],True) is None and interpret(n,Q.mark([1]),True) is None
    assert interpret(n,Q.mark(bits(1,n)),False) is None
print('actual legal histories',hist,'physical Q pass',qs,'invalid Q candidates',badqs,
      'controller updates',updates,'menu Val',menuchecks,'raw Val checks',rawchecks,'max raw',maxraw)
