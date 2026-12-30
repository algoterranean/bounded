"""Native raw witness projections with side metadata absent from raw keys.
Tiny finite controls: not a general certificate-producing source compiler."""
from pathlib import Path
from itertools import product, combinations
from math import gcd
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
def bits(x,n):return tuple(bool(x>>i&1) for i in range(n))
def integer(w):return sum(int(b)<<i for i,b in enumerate(w))
def clause(x,n):return [(i,not b) for i,b in enumerate(bits(x,n))]
# Exposed order of bits is permuted. No N, map or metadata is in header.
per=(2,0,3,1)
def encode(a): return tuple(bits(a,4)[i] for i in per)
def decode(w):
    return sum(int(w[j])<<i for j,i in enumerate(per))
# Two source keys with distinct short leading tautologies. F0 admits
# actual divisors; F1 only proper divisors. Each has an actual unconstrained
# padding bit 4 constrained via a tautological clause.
h=15;B=(1,15)
Fs=[]
for j in (0,1):
    A=[[(4,j==0),(4,j!=0)]]
    for z in range(16):
        w=bits(z,4);a=decode(w)
        if not (a>0 and h%a==0 and (j==0 or 1<a<h)):
            A.append(clause(z,4))
    Fs.append(N.encode_formula(A))
def lift(a):return encode(a)+(False,)
def proj(w):return decode(w[:4])
def V(F,w):return N.raw_verify(F,w)
# Proof obligations checked by full finite truth tables in this fixture.
checks=0
for j,F in enumerate(Fs):
    for w in product((False,True),repeat=5):
        if V(F,w):
            a=proj(w);assert 0<a and h%a==0
            if a in B:assert V(F,lift(a))
        checks+=1
# Exact same actual native code reads the first-literal sign, precomputed
# candidate signs on these two raw fixture keys only.
q=7;rows=[]
for s in range(q):
    for a in range(4):
        if s<q-1:d=s+1
        else:
            # input head has advanced to raw bit index 5, sign token
            # 2=010 or 3=011. First literal positive selects YES.
            d=q if a==1 else q+1
        rows.extend([N.Row(d,(0,)*5+(2,)+(1,)*5)]*243)
E=N.serialize(rows,q,5);q,T=N.parse(E,5)
assert Fs[0][5]==0 and Fs[1][5]==1
saved={};packets=0
# first F1 with invalid w; later repeat with valid hidden factor witness
for j,w in ((0,lift(1)),(1,lift(1)),(1,lift(3)),(0,lift(3))):
    F=Fs[j];M=N.Machine(F,5,q,lambda z,a,b:T[N.scan_index(z,a,b)]);H=[Q.snap(M)]
    while M.s<q:M.step();H.append(Q.snap(M))
    yes=M.s==q
    a=next((lift(t) for t in B if V(F,lift(t))),None)
    assert yes==(a is not None)
    rec=Q.build(E,F,H,1,a)
    if j in saved:assert saved[j]==rec
    saved[j]=rec
    ok=Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(w),rec,(q,T))
    if not ok:
        z=proj(w);assert V(F,w) and z not in B and gcd(z,h) in (3,5)
    print('raw key',j,'terminal',yes,'submitted',proj(w),'Q',ok)
    packets+=1
# Complete factorization enumeration/promise controls on tiny integers.
def divisors(fs):
    L=[1]
    for p,e in fs:L=[d*p**i for d in L for i in range(e+1)]
    return sorted(L)
cnt=0
from math import prod
for e in range(1,5):
  for f in range(1,4):
    for g in range(1,3):
      fs=[(2,e),(3,f),(5,g)];n=prod(p**a for p,a in fs);D=divisors(fs)
      assert len(D)==prod(a+1 for _,a in fs)
      for d in D:assert n%d==0
      assert D==[d for d in range(1,n+1) if n%d==0];cnt+=1
print('raw Val compensation controls',checks,'physical Q',packets,'complete divisor enumerations',cnt)
