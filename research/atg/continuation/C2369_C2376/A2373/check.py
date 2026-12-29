"""Actual old raw keys, new parameter-key escape, disjoint slot control."""
from itertools import product
import catalogue as C
Q=C.Q
# Finite three entries include a duplicate matching later with same sign,
# and an ambient-positive raw whose true witness is excluded diagnostically.
A=[(C.key((0,)),True,(0,)),(C.key((1,)),False,None),
   (C.key((0,)),True,(0,))]
a=(1,0,1,0,0,1)
E,ep,u=C.compile_catalogue(A,a)
qbits=0
for i,(F,yes,w) in enumerate(A):
    z=C.run(E,ep,u,A,F);qbits+=len(z)
    old=(0,)
    assert Q.qcheck(E,u,F,Q.mark(old),z,ep)
    if not yes:assert not Q.qcheck(E,u,F,Q.mark((1,)),z,ep)
# Distinct actual code when changing tail; same old semantics.
E2,ep2,u2=C.compile_catalogue(A,tuple(1-x for x in a))
assert E2!=E
z2=C.run(E2,ep2,u2,A,A[0][0]);qbits+=len(z2)
assert Q.qcheck(E2,u2,A[0][0],Q.mark((0,)),z2,ep2)
# Force all random slot-word bits as actual unit formula, no literal key match.
Fnew=C.key(a);assert all(F!=Fnew for F,yes,w in A)
assert Q.val(Fnew,Q.mark(a))
z=C.run(E,ep,u,A,Fnew);qbits+=len(z)
assert not Q.qcheck(E,u,Fnew,Q.mark(a),z,ep)
print('actual literal old-key fixed catalog and new-parameter forced-unit escape',
      'full Q packets',5,'bits',qbits,'distinct actual code tails',2)
# Exact finite random slot constraints. Each slot width4, first prefix
# reserved, current raw choice depends only on one early free tail bit.
cube=list(product((0,1),repeat=12))
S=[a for a in cube if a[:2]==(1,0)]
# Actual query atom selected via a tail bit in first slot.
for target in (0,1):
    F=C.key((target,))
    atom=[a for a in S if a[2]==target]
    assert all(C.key((a[2],))==F for a in atom)
    # prescribe later two slot prefixes, disjoint from live dependence
    refine=[a for a in atom if a[4:6]==(0,1) and a[8:10]==(1,1)]
    assert len(refine)*16==len(atom)
    assert all(C.key((a[2],))==F for a in refine)
print('actual disjoint slot dense atom controls',2,'full cube',len(cube))
# Actual injective unit raw map on finite random seeds; finite catalog
# can intersect only its literal raw outputs, not all potential seeds.
keys=[C.key(w) for w in product((0,1),repeat=4)]
assert len(set(keys))==16
catalog=[keys[0],keys[3],keys[5]]
assert len(set(keys)&set(catalog))==3
print('injective new-key cube vs independent catalog collisions',len(keys),len(catalog))
