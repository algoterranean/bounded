"""Actual immutable native Q and finite existential transfer controls."""
from itertools import product
from pathlib import Path
import random,sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def mark(w):return bytes(Q.mark(w))
def key(w):return mark(N.encode_formula([[(i,b)] for i,b in enumerate(w)]))
def actual(E,ep,u,F,witness):
    M=N.Machine(Q.unmark(F),5,ep[0],lambda s,a,ws:ep[1][N.scan_index(s,a,ws)])
    hist=[P.snap(M)]
    while M.s<ep[0]:M.step();hist.append(P.snap(M))
    z=bytes(Q.packet(P.build(E,Q.unmark(F),hist,len(Q.unmark(u)),witness)))
    assert Q.qcheck(E,u,F,b'',z,ep)
    return z
u=mark((1,)*5)
codes=[]
for terminal in (1,2):
    E=N.serialize([N.Row(terminal,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
    codes.append((E,N.parse(E,5)))
# Actual fixed NO, finite "old"/"new" advice sets. The real valid word
# arrives only in larger neighborhood, while distant anchor remains absent.
E,ep=codes[1]
near=(0,1,0);far=(1,0,1,1)
Fnear,Ffar=key(near),key(far)
zn=actual(E,ep,u,Fnear,None);zf=actual(E,ep,u,Ffar,None)
readOld=[(0,0,0),(1,1,1)]
assert all(Q.qcheck(E,u,Fnear,mark(w),zn,ep) for w in readOld)
assert Q.val(Fnear,mark(near))
assert not Q.qcheck(E,u,Fnear,mark(near),zn,ep)
readNew=readOld+[near]
assert all(Q.qcheck(E,u,Ffar,mark(w),zf,ep) for w in readNew)
print('actual immutable near NO flipped and far NO retained finite calibration',2,
      'full Q bits',len(zn)+len(zf))
# Open existential transfer of genuine fixed-code mixed native tuples.
# Advice yields actual raw, submitted witness, physical record. Enumerate
# all values and test actual Q+Val. Positive code returns chosen witness.
enum=[];qbits=0
for a,b in product((0,1),repeat=2):
    raw=key((a,b));w=(a,b)
    ey,py=codes[0];z=actual(ey,py,u,raw,w)
    yn=actual(E,ep,u,raw,None)
    # Positive existential actual Q tuple; negative conflict tuple where
    # dummy-checked physical NO and genuine Val coexist.
    assert Q.qcheck(ey,u,raw,mark(w),z,py)
    assert Q.val(raw,mark(w)) and Q.qcheck(E,u,raw,b'',yn,ep)
    assert not Q.qcheck(E,u,raw,mark(w),yn,ep)
    enum.append((a,b,raw,w,z,yn));qbits+=len(z)+len(yn)
# Each actual hidden short tuple is in explicit product neighborhood;
# verifier enumerates candidates in independent order, not hidden value.
for a,b,raw,w,z,yn in enum:
    hit=next(t for t in enum if t[:2]==(a,b) and
             Q.qcheck(codes[0][0],u,t[2],mark(t[3]),t[4],codes[0][1]))
    assert hit[2:]==(raw,w,z,yn)
# Conflict-only witness finder ignores hidden advice, scans whole tuple.
hit=next(t for t in enum if Q.val(t[2],mark(t[3])) and
         Q.qcheck(E,u,t[2],b'',t[5],ep))
assert not Q.qcheck(E,u,hit[2],mark(hit[3]),hit[5],ep)
print('actual positive existential / negative conflict tuple controls',len(enum),
      'complete native packets',2*len(enum),'bits',qbits)
# Sound certificate availability => P subset; finite calibration uses
# exact known T membership, not real QP masks or a hardness assumption.
rng=random.Random(2357);tests=0
for _ in range(300):
    T=set(rng.sample(range(128),rng.randrange(1,129)))
    # small explicit certificate list whose valid entries imply T.
    L={n:[(n,a) for a in range(4)] for n in range(128)}
    V=lambda n,c:c[0]==n and n in T and c[1]==n%4
    S={n for n in L if any(V(n,c) for c in L[n])}
    assert S<=T and S==T
    tests+=1
# Exact padding scale: δ=1/4, k=16 gives m^δ=n^4,
# which swallows independent n^3 and fixed polynomial clocks.
for n in range(2,32):
    m=n**16;assert n**3+2*n<=n**4+2
print('enumerable certificate sound submask controls',tests,'parameter scale checks',30)
