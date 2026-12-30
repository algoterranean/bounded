"""Actual native sign cube in one nonlinear DAG observation fiber."""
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
nxt=1+len(prefixes); m=6; start={}; switches={}; alts={}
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
cache={}
def code():
    key=tuple(rows[N.scan_index(s,3,zero)].dest
              for F,lst in switches.items() for s,u in lst)
    if key not in cache:cache[key]=N.serialize(rows,q,5)
    return cache[key]

# Public circuit: 6 XORs between code rows, 3 chained ANDs, one parity,
# then linearly dependent outputs repeated in many positions.  Inputs
# are physically indexed bits of ACTUAL dense code.
def circuit(E):
    a=[E[i] for i in positions[A]]; b=[E[i] for i in positions[B]]
    x=[u^v for u,v in zip(a,b)]
    g1=x[0]&x[1]; g2=g1&x[2]; g3=g2&x[3]
    parity=sum(x)%2
    return (g1,g2,g3), (parity,g3)
def observation(E):
    _,(p,z)=circuit(E)
    return (p,z,p^z,z^p,p,z,p^z,z)
def fib(F):
    E=code();frozen=observation(E);sol=[]
    # Explicit lifted-graph enumeration: 6 switch vars +3 AND vars,
    # equations 3 quadratic, 2 independent affine output constraints.
    # Sum degrees=8<9; 2^9 complete assignments tested.
    lifted=[]
    for delta in product((0,1),repeat=m):
        overrides={i:E[i]^bit for i,bit in zip(positions[F],delta)}
        class View:
            def __getitem__(self,i):return overrides.get(i,E[i])
        E1=View()
        gs,base=circuit(E1)
        if observation(E1)==frozen:sol.append(delta)
        for yy in product((0,1),repeat=3):
            x=[E1[i]^E1[j] for i,j in zip(positions[A],positions[B])]
            graph=(yy[0]==(x[0]&x[1]) and yy[1]==(yy[0]&x[2]) and yy[2]==(yy[1]&x[3]))
            if graph:
                assert yy==gs
                if (sum(x)%2,yy[2])==circuit(E)[1]:
                    lifted.append((delta,yy))
    assert len(lifted)==len(sol) and len(sol)%2==0
    assert {u for u,y in lifted}==set(sol)
    return [u for u in sol if any(u)],len(sol)
def patch(F):
    frozen=observation(code())
    sol,n=fib(F)
    assert sol
    delta=sol[0]
    assert sum(delta)>=2
    for (s,u),bit in zip(switches[F],delta):
        if bit:put(s,3,u+1,stay)
    assert observation(code())==frozen
    return delta,n
def run(F,submitted):
    E=code();p=N.parse(E,5);assert p
    q0,rs=p;M=N.Machine(F,5,q0,lambda s,a,w:rs[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    while M.s<q0:M.step();H.append(Q.snap(M));assert M.t<=q+1
    sign=M.s==q0;rec=Q.build(E,F,H,8,roster[F] if sign else None)
    ok=Q.check_q(E,Q.mark(F),Q.mark([1]*8),Q.mark(submitted),rec,p)
    assert ok==(sign or not N.raw_verify(F,submitted))
    return sign,ok,rec
base=rows.copy(); obs0=observation(code())
seen=set(); checks=0; liftedchecks=0; sizes=[]; unchanged=0
packets={}; codevectors={}
for signs in product((False,True),repeat=2):
    rows[:]=base
    for F,target in zip(roster,signs):
        if target:
            delta,n=patch(F);sizes.append(n);liftedchecks+=2**(m+3)
    assert observation(code())==obs0
    caps=[]
    for F,target in zip(roster,signs):
        sign,ok,rec=run(F,());checks+=1
        assert sign==target and ok
        packets[(signs,F)]=rec
    seen.add(bytes(code()))
    codevectors[signs]=tuple(rows[N.scan_index(s,3,zero)].dest
              for F,lst in switches.items() for s,u in lst)
assert len(seen)==4
# Directly compare physical Q packets along pairs differing in just other
# key switches, whenever own private vector identical.
for i,F in enumerate(roster):
    for a in codevectors:
        for b in codevectors:
            if a<b and a[i]==b[i] and codevectors[a][i*m:(i+1)*m]==codevectors[b][i*m:(i+1)*m]:
                assert packets[(a,F)]==packets[(b,F)];unchanged+=1
assert unchanged>=2
print('actual native states',q,'switches per key',m,'physical sign patterns',len(seen),
      'one global observation fiber',obs0,'rank2 output constraints',
      'nonlinear gates 3','lifted degree 8<9','fiber sizes',sizes,
      'lifted assignments checked',liftedchecks,'native Q checks',checks,
      'unchanged genuine full other-key packets',unchanged)
