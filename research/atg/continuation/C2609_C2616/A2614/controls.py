"""Actual marked raw CNF and adaptive integer receipt tests.
Large bits paid explicitly; ideal random-hash query experiment is not real hash attack."""
from pathlib import Path
from itertools import product
from random import Random
from math import prod
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N
rng=Random(2614)

def cnf(cs):return bytes(Q.mark(N.encode_formula(cs)))
def witness(bits):return bytes(Q.mark(bits))
def ev(a,x):return sum(c*x**i for i,c in enumerate(a))
def es(a):return ev(a,0)+ev(a,1)

def polyeval(F,x):
    return prod(1-prod((1-x[v]) if s else x[v] for v,s in cl) for cl in F)

def unsat(n):
    return [[(0,1)],[(0,0)]]+[[(i,1)] for i in range(1,n) for _ in range(2)]

def coeff_bound(F,n,rs):
    # Includes every clause/literal exactly and suffix Boolean summation.
    return (1<<(sum(map(len,F))+len(F)+n-len(rs)-1))*prod(max(1,abs(r))**2 for r in rs)

def interp2(f):
    a,b,c=f(0),f(1),f(2)
    c2=(c-2*b+a)//2;c1=b-a-c2
    assert 2*c2==c-2*b+a
    return a,c1,c2

def direct_partial(F,n,rs):
    # Tiny exact Boolean suffix oracle solely as independent control.
    return interp2(lambda x:sum(polyeval(F,rs+[x]+list(tail))
                   for tail in product((0,1),repeat=n-len(rs)-1)))

def emit_adaptive(F,n):
    rs=[];gs=[];a=1
    for i in range(n):
        g=(0,1,-1) if not i else (0,0,a)
        if n<=6:assert direct_partial(F,n,rs)==g
        B=coeff_bound(F,n,rs)
        r=2+B+max(map(abs,g))
        gs.append(g);rs.append(r);a=ev(g,r)
    return rs,gs

def verify_adaptive(F,n,rs,gs,claim):
    if len(gs)!=n or len(rs)!=n:return False
    v=claim
    for i,(r,g) in enumerate(zip(rs,gs)):
        if len(g)!=3 or es(g)!=v:return False
        if r!=2+coeff_bound(F,n,rs[:i])+max(map(abs,g)):return False
        v=ev(g,r)
    return v==polyeval(F,rs)

sizes=[]; native=honest=forged=0
for n in range(1,10):
    F=unsat(n);w=cnf(F)
    if n<=6:
        for bits in product((0,1),repeat=n):
            assert not Q.val(w,witness(bits));native+=1
    rs,gs=emit_adaptive(F,n)
    assert verify_adaptive(F,n,rs,gs,0);honest+=1
    H=sum(abs(c).bit_length()+1 for g in gs for c in g)+sum(r.bit_length() for r in rs)
    sizes.append((n,len(w),H,max(abs(c).bit_length() for g in gs for c in g)))
    # Invent apparently legal coefficients summing to propagated incorrect
    # claim, adapt challenges properly. Last exact evaluation rejects.
    rs2=[];gs2=[];tar=1
    for i in range(n):
        g=(0,tar,0);r=2+coeff_bound(F,n,rs2)+max(map(abs,g))
        rs2.append(r);gs2.append(g);tar=ev(g,r)
    assert not verify_adaptive(F,n,rs2,gs2,1);forged+=1
print("actual raw unsat assignments",native,"honest adaptive receipts",honest,"adaptive false claim rejected",forged)
print("n raw_bits paid_integer_bits largest_coefficient_bits",sizes)
# Height-only lower bound rivals, incl perfectly tight coefficient envelope.
rivals=0
for a in range(2,65):
    for r in range(-40,41):
        if 2*abs(r)+1>a:continue
        q=(-r,2*r+1,a-2)
        assert max(map(abs,q))<=a and ev(q,r)==a*r*r and es(q)==a-1
        rivals+=1
print("tight-envelope same-point false-endpoint rivals",rivals)
# Carry-free signed digits exact threshold and below-threshold witnesses.
carry=sharp=0
for p in (2,3,5,7):
    for k in range(1,4):
        r=p**k
        for d in range(1,5):
            for t in range(200):
                a=[rng.randrange(-(r-1),r) for _ in range(d+1)]
                v=ev(a,r)
                assert (v%(r**(d+1))==0)==all(x==0 for x in a);carry+=1
            for eta in range(1,k*(d+1)):
                c=p**max(0,eta-k*d)
                assert 0<c<r and c*(r**d)%(p**eta)==0;sharp+=1
print("carry-free signed digit tests",carry,"below precision hidden monomial witnesses",sharp)
# Actual one-variable x^2 native source. Every g_r has false endpoint sum0,
# and accepting if public ideal hash lands on r (sufficient event).
f=cnf([[(0,1)],[(0,1)]])
assert Q.val(f,witness([1])) and not Q.val(f,witness([0]))
sim=msgs=0;hit={}
for q in (2,3,5,11,31,127,257):
    allg=[((-r)%q,(2*r+1)%q,-1%q) for r in range(q)]
    assert len(set(allg))==q
    for r,g in enumerate(allg):
        assert es(g)%q==0 and ev(g,r)%q==r*r%q;msgs+=1
    wins=0
    for key in range(600):
        forger=None
        # The ideal hash answers are independent across distinct messages.
        for r,g in enumerate(allg):
            challenge=rng.randrange(q);sim+=1
            if challenge==r:
                assert es(g)%q==0 and ev(g,challenge)%q==challenge*challenge%q
                forger=g;break
        wins+=int(forger is not None)
    hit[q]=wins
print("ideal public keyed-hash candidate checks",msgs,"actual hash queries",sim,"wins/600",hit)
