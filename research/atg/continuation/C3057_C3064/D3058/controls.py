"""Native private-tail patch with observed OLD terminal row unchanged."""
from pathlib import Path
import sys
B0=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B0/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
q=72;degree=9;pbound=2;zero=(0,)*5
A=tuple(N.encode_formula([[(0,True)]]))
B=tuple(N.encode_formula([[(0,False),(0,True)],[(0,True)]]))
assert A!=B and N.raw_verify(A,(1,)) and N.raw_verify(B,(1,))
rows={};active={0};blocked=set();tails={};witness={}
default=N.Row(q+1,(0,)*5+(1,)*6)
def fresh():
    s=next(i for i in range(q) if i not in active|blocked)
    active.add(s);return s
def get(s,a,w,probe=False,end_len=0):
    idx=N.scan_index(s,a,w)
    if idx in rows:return rows[idx]
    if s not in active:
        blocked.add(s);rows[idx]=default
    elif w!=zero:rows[idx]=default
    elif a==3 and not probe and end_len>pbound:
        rows[idx]=default
    else:
        rows[idx]=N.Row(fresh(),(0,)*5+((1,) if a==3 else (2,))+(1,)*5)
    return rows[idx]
def complete():
    E=N.serialize([rows.get(i,default) for i in range(q*N.SCAN_D)],q,5)
    p=N.parse(E,5);assert p
    return E,p
def packet(F,submitted):
    t=[]
    def step(s,a,w):
        if a==3:t.append(N.scan_index(s,a,w))
        return get(s,a,w,end_len=len(t))
    M=N.Machine(F,5,q,step)
    H=[Q.snap(M)]
    while M.s<q:M.step();H.append(Q.snap(M));assert M.t<=q
    sign=M.s==q
    if F not in tails:
        assert not sign and len(set(t))==len(t)>pbound;tails[F]=t
    E,p=complete();rec=Q.build(E,F,H,degree,witness[F] if sign else None)
    ok=Q.check_q(E,Q.mark(F),Q.mark([1]*degree),Q.mark(submitted),rec,p)
    assert ok==(sign or not N.raw_verify(F,submitted))
    return sign,ok,rec
def patch(F,read):
    idx=next(i for i in tails[F] if i not in read)
    # A private end tail row never belongs to another key's tail.
    assert all(idx not in t for G,t in tails.items() if G!=F)
    rows[idx]=N.Row(q,rows[idx].actions);witness[F]=(1,)
    return idx
# Attempt 0: one explicit initial code probe. A first challenge dummy,
# B dummy, then A real witness exposes a false NO. Patch unread row.
root=N.scan_index(0,0,zero);get(0,0,zero,True)
s1,o1,_=packet(A,());s2,o2,b0=packet(B,());s3,o3,_=packet(A,(1,))
assert not(s1 or s2 or s3) and o1 and o2 and not o3
pa=patch(A,{root})
# Attempt 1: A YES; deliberately probe old B terminal AND first
# end-tail row before B's earliest occurrence. Patch third private row.
s1,o1,a1=packet(A,());assert s1 and o1
reads={tails[B][0],tails[B][-1]};assert len(reads)==pbound
before={i:rows[i] for i in reads}
s2,o2,b1=packet(B,(1,));assert not s2 and not o2
pb=patch(B,reads);assert pb not in reads and pb!=tails[B][-1]
# Attempt 2: same earlier A packet and both old B code observations,
# then B now actual YES earlier; no observed code bit changed.
s1,o1,a2=packet(A,());assert s1 and o1 and a1==a2
assert before=={i:rows[i] for i in reads}
s2,o2,b2=packet(B,(1,));assert s2 and o2 and b2.t<b1.t
print('private end-tail lengths',len(tails[A]),len(tails[B]),'actual attempts 3 sign vectors 000,100,110','native Q checks 7 patches 2','old B elapsed',b1.t,'patched B elapsed',b2.t,'observed B rows unchanged',len(reads),'active states',len(active))
