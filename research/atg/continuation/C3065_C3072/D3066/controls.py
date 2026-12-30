"""Native paired-destination switches with nonlinear global-code observations."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
A=tuple(N.encode_formula([[(0,True)]]))
B=tuple(N.encode_formula([[(0,False)]]))
roster={A:(1,),B:(0,)}
assert all(N.raw_verify(F,w) for F,w in roster.items())
prefixes=[()]
for F in roster:
    for i in range(1,len(F)+1):
        if F[:i] not in prefixes:prefixes.append(F[:i])
lookup={F:i+1 for i,F in enumerate(prefixes)}
nxt=1+len(prefixes); m=4; start={}; switches={}; alts={}
def new():
    global nxt
    x=nxt;nxt+=1;return x
for F in roster:
    s=new();start[F]=s;switches[F]=[];alts[F]=[]
    for _ in range(m):
        if nxt%2:new() # unused pad state
        u=new();v=new();assert u%2==0 and v==u+1
        switches[F].append((s,u));alts[F].append(v);s=u
q=nxt+1
if q%2:q+=1
stay=(0,)*5+(1,)*6;move=(0,)*5+(2,)+(1,)*5
zero=(0,)*5
rows=[N.Row(q+1,stay)]*(q*N.SCAN_D)
def put(s,a,d,act):rows[N.scan_index(s,a,zero)]=N.Row(d,act)
put(0,0,lookup[()],move)
for pre,s in lookup.items():
    for b in (0,1):
        if pre+(b,) in lookup:put(s,b+1,lookup[pre+(b,)],move)
    if pre in start:put(s,3,start[pre],stay)
positions={}
for F,lst in switches.items():
    positions[F]=[]
    for (s,u),v in zip(lst,alts[F]):
        put(s,3,u,stay);put(v,3,q,stay)
        row=N.scan_index(s,3,zero)
        low=q+1+row*(N.width(q)+22)+N.width(q)-1
        positions[F].append(low)
def code():return N.serialize(rows,q,5)
def observation(E):
    a=[E[i] for i in positions[A]];b=[E[i] for i in positions[B]]
    return (sum(a+b)%2,(a[0]*a[1]+a[2]*a[3]+b[0]*b[1]+b[2]*b[3]+a[0]*b[0])%2)
obs0=observation(code())
def patch(F):
    E=code();frozen=observation(E);sol=[]
    for delta in product((0,1),repeat=m):
        if not any(delta):continue
        E1=list(E)
        for i,bit in zip(positions[F],delta):E1[i]^=bit
        if observation(E1)==frozen:sol.append(delta)
    assert sol and len(sol)%2==1 # total fiber incl zero even
    delta=sol[0];assert sum(delta)>=2
    for (s,u),bit in zip(switches[F],delta):
        if bit:put(s,3,u+1,stay)
    assert observation(code())==frozen
    return delta,len(sol)+1
def run(F,submitted):
    E=code();p=N.parse(E,5);assert p
    q0,rs=p;M=N.Machine(F,5,q0,lambda s,a,w:rs[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    while M.s<q0:M.step();H.append(Q.snap(M));assert M.t<=q+1
    sign=M.s==q0;rec=Q.build(E,F,H,8,roster[F] if sign else None)
    ok=Q.check_q(E,Q.mark(F),Q.mark([1]*8),Q.mark(submitted),rec,p)
    assert ok==(sign or not N.raw_verify(F,submitted))
    return sign,ok,rec
_,ok,_=run(A,());assert ok
_,ok,_=run(A,roster[A]);assert not ok
d1,f1=patch(A)
s,ok,a1=run(A,());assert s and ok
s,ok,_=run(B,());assert not s and ok
s,ok,_=run(B,roster[B]);assert not s and not ok
d2,f2=patch(B)
s,ok,a2=run(A,());assert s and ok and a1==a2
s,ok,_=run(B,roster[B]);assert s and ok
assert observation(code())==obs0
print('actual paired native states',q,'switches per key',m,'nonzero patch vectors',d1,d2,'even observation fibers',f1,f2,'native Q checks 7','global nonlinear obs and prior full A packet unchanged')
