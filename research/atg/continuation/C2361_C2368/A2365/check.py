"""Actual finite fibers, negligible heavy-count barrier calibration and Q."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import random,sys,math
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
rng=random.Random(2365)
tests=0
for n in range(2,8):
    cube=list(product((0,1),repeat=n))
    for _ in range(60):
        mask=set(rng.sample(cube,rng.randrange(1,len(cube)+1)))
        bad=set(rng.sample(cube,rng.randrange(len(mask))))
        assert mask-bad
        # Exact conditional probability bound.
        lhs=Fraction(len(mask&bad),len(mask))
        rhs=Fraction(len(bad),len(cube))/Fraction(len(mask),len(cube))
        assert lhs<=rhs
        tests+=1
print('exact finite inverse-density / union-survival checks',tests)
# Pair uniform vs arbitrary correlated equal-marginal adaptive choice:
# same marginal laws, radically different joint bad event mass.
for m in range(1,8):
    cube=list(product((0,1),repeat=m))
    ref=Fraction(sum(a==b for a in cube for b in cube),len(cube)**2)
    corr=Fraction(sum(a==a for a in cube),len(cube))
    assert ref==Fraction(1,2**m) and corr==1
print('equal-marginal correlated choice controls',7)
# Finite calibration of the computable negligible event. Real theorem
# simulates actual programs; controls supply finite example halt times.
times={1:3,2:17,3:80,4:None,5:119,6:4}
def f(n):
    i_max=max(1,n.bit_length()-1)
    active=[]
    for i,t in times.items():
        if i>i_max or t is None or t>n:continue
        s=max(2**i,t,2)
        if s<=n<=s+t:active.append(i)
    return min(active+[i_max])
def mass(n):
    return Fraction(1,2**(f(n)*(n-1).bit_length()))
for i,t in times.items():
    if t is None:continue
    s=max(2**i,t,2)
    assert all(mass(n)>=Fraction(1,n**(i+1)) for n in range(s,s+t+1))
    assert sum(mass(n)>=Fraction(1,n**(i+1)) for n in range(2,s+t+1))>=t+1
print('halting interval heavy-count calibrations',sum(t is not None for t in times.values()))
# Actual legal positive raw; deterministic immutable NO under dummy.
# False receipt is accepted precisely on a rare joint parameter event.
def mark(w):return bytes(Q.mark(w))
F=mark(N.encode_formula([[(0,1)]]));W=mark((1,));u=mark((1,)*3)
E=N.serialize([N.Row(2,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
ep=N.parse(E,5)
M=N.Machine(Q.unmark(F),5,1,lambda s,a,ws:ep[1][N.scan_index(s,a,ws)])
hist=[P.snap(M)];M.step();hist.append(P.snap(M))
z=bytes(Q.packet(P.build(E,Q.unmark(F),hist,3,None)))
assert Q.qcheck(E,u,F,b'',z,ep) and Q.val(F,W)
assert not Q.qcheck(E,u,F,W,z,ep)
# Actual FP relative negative receipt verifier accepts on selected event.
def R(a,b):
    return a==b and Q.qcheck(E,u,F,b'',z,ep)
m=4;cube=list(product((0,1),repeat=m))
assert sum(R(a,b) and Q.val(F,W) for a in cube for b in cube)==len(cube)
assert all(R(a,a) and Q.val(F,W) for a in cube)
# Retain dense mask excluding all real conflict fibers; same genuine
# Q packet remains actual, but receipt is not admitted on bad pairs.
good=[(a,b) for a in cube for b in cube if a!=b]
assert all(not R(a,b) for a,b in good)
print('actual false negative receipt paired-fiber checks',len(cube)**2,
      'full native Q packets',1,'bits',len(z))
