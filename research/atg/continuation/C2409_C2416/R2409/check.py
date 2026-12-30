"""Actual native terminal status scan from ONE paid maximum elapsed record.
Finite controls do not implement nonstandard model or assume a uniform cap.
"""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q,N
def raw(i,r):
    # Actual signed family positive iff i<r, varying raw length.
    c=[[(0,1)]] if i<r else [[(0,1)],[(0,0)]]
    c += [[(0,0),(0,1)]]*i
    return enc(c)
def scan(E,ep,Fs,paid):
    """No Q records as input: only actual code and explicit unary cap."""
    assert all(v==1 for v in paid)
    cap=len(paid);q,rs=ep;out=[]
    for F in Fs:
        M=N.Machine(Q.unmark(F),5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
        M.run(cap)
        out.append(None if M.s<q else M.s==q)
    return out
E,ep,u=compile_portfolio(((1,),))
packets=bits=paircross=scanchecks=failedcaps=0
for ell in range(1,5):
    for r in range(1,ell+1):
        Fs=[raw(i,r) for i in range(ell+1)]
        # All individual records are used ONLY to independently validate the finite fixture.
        old=[]
        for i,F in enumerate(Fs):
            z,hit,T=run_portfolio(E,ep,u,((1,),),F)
            assert Q.qcheck(E,u,F,bytearray(),z,ep)
            assert bool(hit is not None)==(i<r)
            rec=Q.decode(E,F,u,z,ep);assert rec.t==T
            old.append((F,z,T))
            packets+=1;bits+=len(z)
        idx=max(range(ell+1),key=lambda i:old[i][2]);F,z,_=old[idx]
        rec=Q.decode(E,F,u,z,ep)
        # Only one supplied maximum-time physical packet pays the unary simulation horizon.
        assert rec.t < len(rec.trace);paid=(1,)*rec.t
        status=scan(E,ep,Fs,paid)
        assert status==[i<r for i in range(ell+1)]
        cross=next(i for i in range(1,ell+1) if status[i-1] and not status[i])
        assert cross==r
        # Local actual adjacent pair, genuine predecessor witness and actual next NO packet.
        fprev=Fs[cross-1];fnext=Fs[cross]
        assert Q.val(fprev,Q.mark((1,))) and not Q.val(fnext,Q.mark((1,)))
        assert Q.qcheck(E,u,fnext,bytearray(),old[cross][1],ep)
        assert not Q.decode(E,fnext,u,old[cross][1],ep).yes
        paircross+=1
        scanchecks+=len(Fs)
        bad=scan(E,ep,Fs,paid[:-1]);missing=next(i for i,v in enumerate(bad) if v is None)
        assert old[missing][2]==rec.t
        failedcaps+=1
print('actual native Q packets',packets,'bits',bits,'status scans',scanchecks,
      'adjacent genuine pairs',paircross,'one-less-cap failures',failedcaps,flush=True)

# Marked variable-length witnesses in fixed slab. Header one-hot length, payload
# padded to B. A first-bad function scans actual Val and actual local decode.
def block(w,B):
    a=Q.unmark(w);assert a is not None and len(a)<=B
    n=len(a);return tuple(int(j==n) for j in range(B+1))+tuple(a)+(0,)*(B-n)
def decode(b,B):
    hl=b[:B+1];a=b[B+1:]
    if len(b)!=2*B+1 or sum(hl)!=1:return None
    n=hl.index(1)
    if any(a[n:]):return None
    return Q.mark(a[:n])
def first_bad(Fs,roster,B):
    if len(roster)!=(2*B+1)*len(Fs):return -1
    for i,F in enumerate(Fs):
        w=decode(roster[i*(2*B+1):(i+1)*(2*B+1)],B)
        if w is None or not Q.val(F,w):return i
    return None
append=mutchecks=0
for B in range(1,6):
    Fs=[];pack=()
    for i in range(B+1):
        length=i;word=tuple((i+j)&1 for j in range(length))
        F=enc([[(j,b)] for j,b in enumerate(word)])
        w=Q.mark(word)
        assert Q.val(F,w)
        assert first_bad(Fs,pack,B) is None
        pack+=block(w,B);Fs.append(F)
        assert first_bad(Fs,pack,B) is None;append+=1
    for j in range(len(pack)):
        bad=pack[:j]+(1-pack[j],)+pack[j+1:];i=first_bad(Fs,bad,B)
        assert i is not None
        b=decode(bad[i*(2*B+1):(i+1)*(2*B+1)],B)
        assert b is None or not Q.val(Fs[i],b);mutchecks+=1
print('actual roster append steps',append,'first-bad mutation checks',mutchecks)
# Actual length/halving prefix relation, independent of specific solver.
prefixchecks=0
for t in range(512):
    ell=t.bit_length();chain=[t>>(ell-i) for i in range(ell+1)]
    assert chain[0]==0 and chain[-1]==t
    for i in range(1,ell+1):
        assert chain[i]//2==chain[i-1] and chain[i].bit_length()==i
        prefixchecks+=1
print('actual binary halving-chain edges',prefixchecks)
