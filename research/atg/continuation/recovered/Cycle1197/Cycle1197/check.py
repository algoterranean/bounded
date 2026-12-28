from random import Random
from itertools import product
from fractions import Fraction
rng=Random(1197)

# Conditional dense-good/rare-inverter selection, exhaustive all subsets on a
# six-point universe and a sample of multi-bad families. This validates the
# finite selection inequality; toy sets are not crypto security tests.
N=6;U=set(range(N));sets=[{j for j in U if b>>j&1} for b in range(1<<N)]
controls=0
for good in sets:
 for a in sets:
  for b in sets:
   if len(good)>len(a)+len(b):
    assert good-(a|b)
    controls+=1
print('dense-good rare-set avoidance controls:',controls)
dens=0
for k in range(1,50):
 for logm in range(4,100):
    L=k*(k+1)//2*logm
    gamma=Fraction(1,3)
    # compare k*2^-gamma L with 2^-(k+1), avoid huge ints via exact exponents
    if gamma*L > k+1+k.bit_length():
        assert k < 1<<(int(gamma*L)-k-1)
        dens+=1
print('diagonal security-density exponent controls:',dens)
# Public seed inversion with toy permutations and actual bounded decoder rows.
toy=0
for l in range(2,7):
    n=1<<l
    for _ in range(120):
        g=list(range(n));rng.shuffle(g)
        inv={y:x for x,y in enumerate(g)}
        # brute force decoder for every fixed finite stage.
        for y in range(n):
            assert g[inv[y]]==y
            toy+=1
        # select one label-good parameter outside all decoder success sets
        good={y for y in range(n) if rng.randrange(2)==0}
        decs=[rng.randrange(n) for _ in range(min(3,n//2))]
        bad={g[d] for d in decs}
        if len(good)>len(decs):
            y=min(good-bad)
            assert all(g[d]!=y for d in decs)
            assert any(g[x]==y for x in range(n))
            toy+=1
print('toy inverse/absent-fixed-decoder controls:',toy)

# Genuine CNF restriction SAT equivalence, including empty clause/conjunction.
def sat(F,n):
    return any(all(any(((a>>(abs(t)-1))&1)==(t>0) for t in C) for C in F) for a in range(1<<n))
def restrict(F,v,b):
    out=[]
    for C in F:
        if (v if b else -v) in C:continue
        out.append(tuple(t for t in C if t!=(-v if b else v)))
    return tuple(out)
rec=0
for n in range(1,6):
    lits=[i*s for i in range(1,n+1) for s in (1,-1)]
    for _ in range(2400):
        F=tuple(tuple(rng.choice(lits) for _ in range(rng.randrange(4))) for _ in range(rng.randrange(6)))
        for v in range(1,n+1):
            assert sat(F,n)==(sat(restrict(F,v,False),n) or sat(restrict(F,v,True),n))
            rec+=1
        # follow true-prefix decisions into a full satisfying assignment.
        G=F;vals=[]
        if sat(F,n):
            for v in range(1,n+1):
                H=restrict(G,v,False)
                b=not sat(H,n)
                G=restrict(G,v,b);assert sat(G,n)
                vals.append(b)
            assert all(any(vals[abs(t)-1]==(t>0) for t in C) for C in F)
            rec+=1
print('CNF recurrence and prefix-path controls:',rec)
# arbitrary certificate subsets: actual truth bit separates any sound pair,
# and if each side complete any separator equals truth.
sep=0
for truth in [False,True]:
 for P in sets:
  for Q in sets:
   if (P and not truth) or (Q and truth):continue
   assert all(truth for _ in P) and all(not truth for _ in Q)
   if P or Q:
    for d in (False,True):
     if all(d for _ in P) and all(not d for _ in Q):assert d==truth
   sep+=1
print('sound-certificate separator controls:',sep)
