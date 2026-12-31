"""Finite paid-time native replay and one-good-length compact-bit controls.
Small explicit formula deck, not arbitrary oracle interpreter implementation."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
fdeck=[[],[[(0,True)]],[[(0,True)],[(0,False)]],
       [[(0,False),(1,True)]],[[(1,True)],[(0,False),(1,False)]], [[]]]
raw=[tuple(N.encode_formula(f))for f in fdeck]
width=[max((i for c in f for i,b in c),default=-1)+1 for f in fdeck]
good=(128,256,512);valcalls=0
def bundle(idx):
    global valcalls
    F=raw[idx];a=width[idx]
    S=[]
    for w in product((0,1),repeat=a):
        valcalls+=1
        if N.raw_verify(F,w):S.append(w)
    return (1,)+min(S)if S else (0,)
def pack(idx,mode,j,m):
    z=tuple(N.bits(idx,8))+tuple(N.bits(mode,2))+tuple(N.bits(j,16))
    return z+(0,)*(m-len(z))
def val(bits):return int(''.join(map(str,bits))or '0',2)
queries=0
def query(q,advice):
    global queries
    queries+=1
    i=val(q[:8]);mode=val(q[8:10]);j=val(q[10:26]);assert not any(q[26:])
    if len(q)not in good or advice!=1:return 0
    v=bundle(i)
    if mode==0:return N.bits(len(v),8)[j]
    return v[j]if j<len(v)else 0
def recover(i,m):
    # enumerate whole candidate advice, never mix bits across advice
    for adv in (0,1):
        size=val(tuple(query(pack(i,0,j,m),adv)for j in range(8)))
        w=tuple(query(pack(i,1,j,m),adv)for j in range(size))
        if w and w[0] and N.raw_verify(raw[i],w[1:]):return w[1:]
    return None
qc=paid=trace=out=bad=0
for i,F in enumerate(raw):
    expected=bundle(i)
    for m in good:
        a=recover(i,m);out+=1
        assert (a is not None)==bool(expected[0])
        if a is not None:assert a==expected[1:]
        # actual fixed terminal chain has time q, known by physical replay
        q=1+(i%3);yes=a is not None
        rows=tuple(N.Row((s+1)if s+1<q else (q if yes else q+1),
                         w+(1,1,1,1,1,1))
                   for s in range(q)for _ in range(4)for w in product(range(3),repeat=5))
        E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
        def replay():
            M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
            snap=[P.snap(M)]
            while M.s<q:M.step();snap.append(P.snap(M))
            return snap
        sn=replay();T=(1,)*(len(sn)-1) # actual paid unary elapsed carrier
        rec=P.build(E,F,sn,2,a);assert rec.t==len(T)
        sn2=replay();assert len(sn2)==len(T)+1
        rec2=P.build(E,F,sn2,2,a)
        assert rec2.trace==rec.trace and rec2.clock==rec.clock
        assert P.check_q(E,P.mark(F),P.mark((1,1)),P.mark(()),rec2,(q,rows))
        qc+=1;paid+=len(T);trace+=len(rec.trace)
        if expected[0]:
            assert recover(i,384)is None;bad+=1 # intentionally wrong outside good lengths
print('actual raw padded output cases',out,'compact bit queries',queries,
      'raw Val evaluations inside bit decoder',valcalls,'off-good failures',bad)
print('actual native Q paid horizon replays',qc,'unary elapsed bits',paid,'packed trace bits',trace)
# Exact arithmetic on logarithms; no huge history allocation.
ordinary=logarithmic=gap=0
for p in (32,64,128,256,512,1024):
    for K in (3,4,5):
        for r in (1,2,3,4,5):
            A=K-1
            start=1<<p
            ell=(1<<p)//100
            lg=p*K**(r-1)
            if lg*A<=ell:
                assert all(p*K**j<=lg for j in range(r))
                ordinary+=1
            lg2=p**(K**(r-1))
            if lg2**A<=ell:
                assert all((p**(K**j))**A <= p**(K**(j+1))for j in range(r-1))
                logarithmic+=1
    for j in (1,2,4,8):
        assert p>j and p*p>p*j
        pnext=(1<<(p*j))+1
        assert pnext>1<<(p*j);gap+=1
print('symbolic ordinary robust windows',ordinary,'log-robust paid windows',logarithmic,
      'separated power-window gaps',gap)
