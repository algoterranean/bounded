"""Actual layered router address decoding and first-target fibers."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
A=tuple(N.encode_formula([[(0,True)]])); B=tuple(N.encode_formula([[(0,False)]]))
roster={A:(1,),B:(0,)}
assert all(N.raw_verify(F,w) for F,w in roster.items())
# Two physically different source nodes, one shared next-layer target pool.
# Repeated target labels model the repeated same-target palette of R3081.
labels={A:[2,1,2],B:[1,2,2,3]}
prefixes=[()]
for F in roster:
    for i in range(1,len(F)+1):
        if F[:i] not in prefixes:prefixes.append(F[:i])
lookup={F:i+1 for i,F in enumerate(prefixes)}
nxt=1+len(prefixes)
def new():
    global nxt
    t=nxt;nxt+=1;return t
pool={j:new() for j in (1,2,3)}
invpool={v:k for k,v in pool.items()}
start={}; switches={}
for F,seq in labels.items():
    s=new();start[F]=s;switches[F]=[]
    for lab in seq:
        if nxt%2:new()
        u=new();v=new()
        assert u%2==0 and v==u+1
        switches[F].append((s,u,lab));s=u
q=nxt+1
if q%2:q+=1
stay=(0,)*5+(1,)*6;move=(0,)*5+(2,)+(1,)*5
zero=(0,)*5
rows=[N.Row(q+1,stay)]*(q*N.SCAN_D)
def put(s,a,d,act): rows[N.scan_index(s,a,zero)]=N.Row(d,act)
put(0,0,lookup[()],move)
for pre,s in lookup.items():
    for b in (0,1):
        if pre+(b,) in lookup:put(s,b+1,lookup[pre+(b,)],move)
    if pre in start:put(s,3,start[pre],stay)
positions={}
for F,lst in switches.items():
    positions[F]=[]
    for s,u,lab in lst:
        put(s,3,u,stay);put(u+1,3,pool[lab],stay)
        row=N.scan_index(s,3,zero)
        low=q+1+row*(N.width(q)+22)+N.width(q)-1
        positions[F].append(low)
for p in pool.values():put(p,3,q,stay)
initial=bytes(N.serialize(rows,q,5))
assert all(initial[i]==0 for lst in positions.values() for i in lst)
def assign(x,y):
    for F,bits in ((A,x),(B,y)):
        for (s,u,lab),b in zip(switches[F],bits):put(s,3,u+b,stay)
def run(F,packet=False):
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[Q.snap(M)] if packet else []
    address=0
    while M.s<q:
        M.step()
        if M.s in invpool:
            assert address==0
            address=invpool[M.s]
        if packet:hist.append(Q.snap(M))
        assert M.t<=q+1
    assert (M.s==q)==(address!=0)
    return address,hist
def decoder(bits,seq):
    # One AND per later switch; first selected mask is affine x0.
    u=bits[0];seen=u;z=seq[0]*u;ands=0
    for b,lab in zip(bits[1:],seq[1:]):
        u=b&(1^seen);ands+=1
        seen^=u;z^=lab*u
    return z,ands
# Chosen output bit differs between last target and no-route.
chosen={A:1,B:0}; counts={A:0,B:0}; joint=0; actualCount=0
for x in product((0,1),repeat=len(labels[A])):
    for y in product((0,1),repeat=len(labels[B])):
        assign(x,y)
        za,_=run(A);zb,_=run(B);actualCount+=2
        ca,ta=decoder(x,labels[A]);cb,tb=decoder(y,labels[B])
        assert (za,zb)==(ca,cb) and ta+tb==5
        joint+=((za>>chosen[A])&1)*((zb>>chosen[B])&1)
for F in roster:
    sz=len(labels[F]);select=chosen[F]
    counts[F]=sum((decoder(bits,labels[F])[0]>>select)&1 for bits in product((0,1),repeat=sz))
    assert counts[F]%2
assert joint==counts[A]*counts[B] and joint%2
# Validate actual dense native bit locations, parsing, first-terminal Q.
checks=0
for x,y in [((0,0,0),(0,0,0,0)),((0,0,1),(0,0,0,1)),
            ((0,1,1),(1,1,0,1))]:
    assign(x,y);E=N.serialize(rows,q,5);p=N.parse(E,5);assert p and p[0]==q and list(p[1])==rows
    assert {i for i,(u,v) in enumerate(zip(initial,E)) if u!=v}=={
        i for F,b in ((A,x),(B,y)) for i,t in zip(positions[F],b) if t}
    for F in roster:
        a,H=run(F,True)
        rec=Q.build(E,F,H,8,roster[F] if a else None)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*8),Q.mark(()),rec,p);checks+=1
# Distinct first-target palette quantitative support: transcript rank charge
# C=1 imposes parity zero; all but the final slot attainable as first.
m=6
S=[x for x in product((0,1),repeat=m) if sum(x)%2==0]
targets={x.index(1) for x in S if any(x)}
assert len(targets)==m-1
print('actual pooled native states',q,'repeated-label router slots',len(labels[A]),len(labels[B]),
      'actual dense transition runs',actualCount,'selected odd output counts',list(counts.values()),
      'joint odd fiber',joint,'exact shared nonlinear bound/upper',5,
      'native Q checks',checks,'distinct-target parity fiber',len(S),'attainable targets',len(targets))
