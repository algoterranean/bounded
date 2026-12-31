"""Exact padded-length prefix Val and actual two-key physical Q controls.
Toy fixed first-match machine, not serialized arbitrary proof compiler."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
fs=[[],[[(0,True)]],[[(0,False)]],[[(0,True)],[(0,False)]],
    [[(0,True),(1,False)]],[[(1,True)],[(0,False),(1,True)]]]
F=[tuple(N.encode_formula(f)) for f in fs]
width=[max((i for c in f for i,s in c),default=-1)+1 for f in fs]
good=(128,192,256);checks=queries=wrong=0
def pack(f,p,m):
    x=tuple(N.bits(len(f),16))+tuple(f)+tuple(N.bits(len(p),16))+tuple(p)
    assert len(x)<=m
    return x+(0,)*(m-len(x))
def val(bits):
    return int(''.join(map(str,bits)) or '0',2)
def decision(q):
    if len(q) not in good:return True # deliberate off-menu error
    n=val(q[:16]);f=q[16:16+n]
    k=val(q[16+n:32+n]);p=q[32+n:32+n+k]
    assert not any(q[32+n+k:])
    return any(N.raw_verify(f,w) and w[:k]==p and len(w)>=k
               for l in range(3)for w in product((0,1),repeat=l))
def recover(f,a,m):
    global queries
    queries+=1
    if not decision(pack(f,(),m)):return None
    p=()
    for j in range(a):
        queries+=1
        p=p+(0 if decision(pack(f,p+(0,),m)) else 1,)
    assert N.raw_verify(f,p)
    return p
answers=[]
for f,a in zip(F,width):
    ws=[w for w in product((0,1),repeat=a)if N.raw_verify(f,w)]
    for m in good:
        got=recover(f,a,m);checks+=1
        assert got==(ws[0]if ws else None)
        if not ws:
            assert decision(pack(f,(),224));wrong+=1
    answers.append(ws[0]if ws else None)
print('padded exact good lengths',good,'actual raw recovery cases',checks,
      'actual prefix queries',queries,'deliberately wrong off-menu',wrong)
# Actual literal first-match machine on F1 and one fallback sign.
# It runs a fixed physical scanner, not a new general self-replay compiler.
def code(f,first,other):
    q=len(f)+2
    def terminal(yes):return q if yes else q+1
    rows=[]
    for s in range(q):
        for a in range(4):
            for w in product(range(3),repeat=5):
                move=1
                if s==0:
                    d=1 if a==0 else terminal(other);move=2 if a==0 else 1
                elif s==len(f)+1:
                    d=terminal(first if a==3 else other)
                elif a==1+f[s-1]:
                    d=s+1;move=2
                else:d=terminal(other)
                rows.append(N.Row(d,w+(move,1,1,1,1,1)))
    rs=tuple(rows);E=N.serialize(rs,q,5)
    assert N.parse(E,5)==(q,rs)
    return E,q,rs
def receipt(E,q,rs,f,ans):
    M=N.Machine(f,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    snaps=[P.snap(M)]
    while M.s<q:
        M.step();snaps.append(P.snap(M));assert M.t<=len(f)+2
    return P.build(E,f,snaps,2,ans)
qc=bits=tr=clock=rep=fresh=0
for i in (0,1,3):
    f=F[i];ans=answers[i]
    for other in (False,True):
        E,q,rs=code(f,ans is not None,other);bits+=len(E)
        z=receipt(E,q,rs,f,ans)
        for j,g in enumerate(F[:4]):
            for w in product((0,1),repeat=width[j]):
                if i==j:
                    z2=receipt(E,q,rs,g,ans)
                    assert z2.trace==z.trace and z2.assignment==z.assignment
                    rep+=1
                else:
                    valid=N.raw_verify(g,w)
                    if valid!=other:continue
                    z2=receipt(E,q,rs,g,w if valid else None);fresh+=1
                assert P.check_q(E,P.mark(f),P.mark((1,1)),P.mark(()),z,(q,rs))
                assert P.check_q(E,P.mark(g),P.mark((1,1)),P.mark(w),z2,(q,rs))
                qc+=2;tr+=len(z.trace)+len(z2.trace);clock+=len(z.clock)+len(z2.clock)
print('actual two-key native Q checks',qc,'repeat pairs',rep,'fresh pairs',fresh,
      'dense code bits',bits,'physical trace bits',tr,'clipped clock bits',clock)
