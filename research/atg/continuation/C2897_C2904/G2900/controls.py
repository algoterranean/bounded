"""Exact independent physical-seed high-success bounds and biased/correlated attacks."""
from pathlib import Path
import itertools,collections,sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2009_C2016/G2012')]
import outer as V
def raw(cs):return V.mark(V.N.encode_formula(tuple(tuple((abs(l)-1,int(l>0)) for l in c) for c in cs)))
def arith(cs,x,p):
    z=1
    for c in cs:
        f=1
        for l in c:f=f*(1-x[l-1] if l>0 else x[-l-1])%p
        z=z*(1-f)%p
    return z
def ev(q,z,p):return sum(a*pow(z,i,p) for i,a in enumerate(q))%p
def sump(q,p):return (ev(q,0,p)+ev(q,1,p))%p
U=[(1,),(-1,),(2,-2)] # actual native UNSAT, nonzero off Boolean
S=[(1,-1),(2,-2)] # actual native SAT, full model count4
assert all(not V.val(raw(U),V.mark(x)) for x in itertools.product((0,1),repeat=2))
assert all(V.val(raw(S),V.mark(x)) for x in itertools.product((0,1),repeat=2))
p=11;L=p.bit_length();N=1<<L
dist=[i%p for i in range(N)]
assert max(collections.Counter(dist).values())<=2
# Actual first coefficient Q1 from summing Boolean x.
q1=(0,2,p-2)
assert all(ev(q1,r,p)==sum(arith(U,(r,x),p) for x in (0,1))%p for r in range(p))
# Boolean-only: send fake identically zero (wrong first derivative0),
# then honest Q2 at Boolean r=0/1 (zero). Perfect on all raw Boolean seeds.
for a,b in itertools.product((0,1),repeat=2):
    fake=(0,0,0);hon=(0,0,0)
    assert sump(fake,p)==0 and sump(hon,p)==ev(fake,a,p)==0
    assert ev(hon,b,p)==arith(U,(a,b),p)
print('actual Boolean wrong-first attack 4/4; true derivative2, fake0')
# For false initial sum on satisfying all-Boolean n-variable native CNF,
# false residual survives only all-zero path; use exact linear correction.
for n in (2,3,4,5,6):
    G=[(i,-i) for i in range(1,n+1)]
    c=0
    for xs in itertools.product((0,1),repeat=n):
        w=0
        for i,z in enumerate(xs):
            truth=pow(2,n-i-1,p);parent=(2*truth)%p;delta=(w-parent)%p
            # honest local polynomial truth*(1-z+z²), correction delta*(1-z)
            msg=((truth+delta)%p,(-truth-delta)%p,truth)
            assert sump(msg,p)==w
            w=ev(msg,z,p)
        accepted=w==arith(G,xs,p)
        assert accepted==any(xs)
        c+=accepted
    print('native SAT Boolean-only n',n,'false-claim accept',c,'of',2**n)
# Uniform marginals, reused random r: first fake claim0, second adapt polynomial
# with endpoint sum0 and exact value P_S(r,r) at predictable repeated challenge.
for r in range(p):
    want=arith(S,(r,r),p);fake1=(0,0,0)
    if r==0:fake2=(want,-2*want,0)
    elif r==1:fake2=(-want,2*want,0)
    else:
        k=want*pow(r*(1-r),-1,p)%p;fake2=(0,k,-k)
    assert sump(fake1,p)==0 and sump(fake2,p)==ev(fake1,r,p)==0
    assert ev(fake2,r,p)==want
print('native SAT reused uniform field challenge accepts',p,'of',p)
# Exact optimal adaptive second response against every WRONG first polynomial.
# Fresh physical seeds independent, biased residue mass via mod reduction.
P=list(itertools.product(range(p),repeat=3))
for F,correct,initial_false in [(U,q1,False),(S,None,True)]:
    truth=[[arith(F,(a,b),p) for b in dist] for a in range(p)]
    best=[]
    for a in range(p):
        vals=[0]*p
        for msg in P:
            total=sump(msg,p)
            win=sum(ev(msg,b,p)==t for b,t in zip(dist,truth[a]))
            vals[total]=max(vals[total],win)
        best.append(vals)
    mx=0
    for first in P:
        if sump(first,p)!=0 or first==correct:continue
        won=sum(best[a][ev(first,a,p)] for a in dist)
        mx=max(mx,won)
        # d=2, two rounds, max mass2/N -> 8N out of N^2.
        assert won<=8*N
    print('optimal adaptive fresh physical attack',('SAT' if initial_false else 'UNSAT wrong first'),'max',mx,'of',N*N,'union bound',8*N)
# Check exact max root mass for all nonzero degree≤2 polys, and residue
# preimage bound for many physical lengths.
checks=0
for q in P:
    if q==(0,0,0):continue
    roots=[r for r in range(p) if ev(q,r,p)==0]
    assert len(roots)<=2
    assert sum(ev(q,r,p)==0 for r in dist)<=4
    checks+=1
for p0 in range(2,128):
    N0=1<<(p0-1).bit_length()
    for x in range(N0):assert x//p0<=1
print('nonzero degree≤2 root mass checks',checks)
