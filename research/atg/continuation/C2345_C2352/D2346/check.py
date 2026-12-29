from pathlib import Path
from itertools import product
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as P
Q,N,Pack=P.Q,P.N,P.P
F0=P.enc((((0,0),),));F1=P.enc((((0,1),),))

def first():return F0,Q.mark((1,))
def nextpair(E,ep,u,z,bad=False):
    rec=Q.decode(E,F0,u,z,ep);assert rec is not None
    if bad and not rec.yes:return F0,Q.mark((0,))
    return F1,Q.mark((1,))

def capped_packet(E,ep,u,A,F,cap):
    # Actual native row-step cap and exact physical packet-length cap before
    # materializing the complete packet. Diagnostic does not claim exact
    # universal-interpreter timing of this Python helper.
    raw=Q.unmark(F);q,rs=ep;d=len(Q.unmark(u));M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)]);rows=[Pack.snap(M)]
    while M.s<q and M.t<cap:M.step();rows.append(Pack.snap(M))
    if M.s<q:return None
    hit=next((w for w in A if Q.val(F,Q.mark(w))),None);assert (M.s==q)==(hit is not None)
    T=M.t; tlen=len(Q.intbits(T));trace=Pack.shape(q,len(raw),T);clock=(d+1)*(T+1)+1;alen=len(Q.mark(hit or ()))
    size=2*(tlen+1+trace+clock+alen)+6
    if size>cap:return None
    z=Q.packet(Pack.build(E,raw,rows,d,hit));assert len(z)==size and Q.qcheck(E,u,F,bytearray(),z,ep)
    return z

E,ep,u=P.compile_portfolio(((1,),));F,w=first();z0,h,_=P.run_portfolio(E,ep,u,((1,),),F);assert h is None and Q.qcheck(E,u,F,w,z0,ep)
F2,w2=nextpair(E,ep,u,z0);z1,h,_=P.run_portfolio(E,ep,u,((1,),),F2);assert h==(1,) and Q.qcheck(E,u,F2,w2,z1,ep)
Fb,wb=nextpair(E,ep,u,z0,True);assert Fb==F0 and Q.val(Fb,wb) and not Q.qcheck(E,u,Fb,wb,z0,ep)
assert Q.val(F0,Q.mark((0,))) # ambient valid witness intentionally outside good source challenges
print('actual local-source candidate Q good first NO + YES',len(z0),len(z1),'ambient F0 valid witness omitted; bad repeated challenge fails same NO',flush=True)

# Actual companion capped source rows. Larger caps cannot alter a completed
# earlier packet/challenge, and abort yields invalid marker. Both good and bad
# source variants use actual native records.
def replaycap(i,a,n,bad):
    if i==0:return first()
    z=capped_packet(E,ep,u,((1,),),F0,n**a)
    return (None,bytearray()) if z is None else nextpair(E,ep,u,z,bad)

goodcount=badcount=checks=0
for n in range(2,14):
  for bad in (False,True):
    for i in (0,1):
      prev=bytearray()
      for a in range(1,7):
        F,w=replaycap(i,a,n,bad)
        if prev:assert w==prev
        prev=w
        v=Q.val(F0,w)
        if bad:badcount+=v
        else:goodcount+=v
        checks+=1
assert goodcount==0 and badcount>0
# Count-valid spec admits F0 only: every bounded good source challenge has
# zero conflicts; old global checker would have ambient h=(0,) conflict.
# Bad variant detects violated zero modulus once a genuine replay completes.
blacklisted=False;permits=0
for n in range(2,14):
    hits=sum(Q.val(F0,replaycap(1,a,n,True)[1])for a in range(1,7))
    if hits:blacklisted=True
    if not blacklisted:permits+=1
assert blacklisted
print('actual bounded replay nesting/Val comparisons',checks,'local good conflicts',goodcount,'bad conflicts',badcount,'bad zero-bound blacklist after permits',permits,flush=True)

H,hp,v=P.compile_portfolio(((0,),(1,)));F,w=first();z,hit,_=P.run_portfolio(H,hp,v,((0,),(1,)),F)
assert hit==(0,) and Q.qcheck(H,v,F,w,z,hp)
F2,w2=nextpair(H,hp,v,z,True);z2,hit,_=P.run_portfolio(H,hp,v,((0,),(1,)),F2)
assert hit==(1,) and Q.qcheck(H,v,F2,w2,z2,hp)
print('actual repaired bad-source same code two YES packets',len(z)+len(z2),flush=True)

# Finite nested row partial→total running-majorant calibration. Each round
# has fixed least nonempty cap (or all empty), bounds only nonempty rows.
rng=random.Random(2346);rows=0
for _ in range(120):
    starts=[rng.randrange(0,8)for _ in range(20)]
    active=[{j for j,s in enumerate(starts)if s<=a and s<7}for a in range(7)]
    firsta=next((a for a,A in enumerate(active)if A),None)
    partial={a:len(A)+rng.randrange(4)for a,A in enumerate(active)if A}
    assert all(active[a]<=active[a+1]for a in range(6))
    for a,A in enumerate(active):
        total=0 if firsta is None or a<firsta else max(partial[k]for k in range(firsta,a+1))
        assert len(A)<=total;rows+=1
print('finite nested partial-to-total count modulus rows',rows,flush=True)
