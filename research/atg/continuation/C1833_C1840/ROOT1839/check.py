from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(1839)
checks=0; tight=0
# Exact worst-start mixing leakage for arbitrary decoders and initial-witness-dependent laws.
# Choose all maps y->candidate nonce, adversarially choose source witness separately for each nonce.
for R,Y,states,C in [(2,3,3,1),(3,4,4,2),(4,4,4,4)]:
    for trial in range(35):
        ref=[rng.randint(1,4) for _ in range(Y)]; total=sum(ref); mu=[Q(t,total) for t in ref]
        laws=[]
        for s in range(states):
            if C==1:
                laws.append(mu); continue
            # random integer distribution dominated by C*mu on the same denominator
            caps=[C*t for t in ref]; bins=[0]*Y
            for _ in range(total):
                i=rng.choice([i for i in range(Y) if bins[i]<caps[i]]); bins[i]+=1
            laws.append([Q(t,total) for t in bins])
        for D in product(range(R),repeat=Y):
            # each target nonce chooses worst initial witness independently
            weighted=sum(max(sum(law[y] for y in range(Y) if D[y]==r) for law in laws) for r in range(R))/R
            assert weighted<=Q(C,R)
            tight+=weighted==Q(C,R); checks+=1
print('exact adversarial decoder likelihood controls:', checks, 'tight:', tight)
# Uniform common-law samples in a verified affine fiber; support exponential in nullity, loss=0.
fixtures=0; points=0
for d in range(1,9):
    for rank in range(d+1):
        for tr in range(10):
            # independent triangular basis of dimension d-rank; each free coordinate has unique leading bit
            k=d-rank; basis=[(1<<i)|(rng.randrange(1<<rank)<<k) for i in range(k)]
            z=rng.randrange(1<<d); allsol=[]
            for bits in product((0,1), repeat=k):
                y=z
                for b,v in zip(bits,basis):
                    if b:y^=v
                allsol.append(y)
            assert len(set(allsol))==2**k
            # all genuine starts produce same output multiset by ignoring start after verification
            for x in allsol:
                assert set(x^z^y for y in allsol)==set(allsol)
                points+=len(allsol)
            fixtures+=1
print('affine fixtures:', fixtures, 'actual start/output points:', points)
# Arbitrarily large mode supports: worst-start distribution supported on a fixed single mode,
# a mixture of modes has domination exactly number of modes, independent of within-mode size.
count=0
for modes in range(1,10):
    for width in range(1,64):
        mu=Q(1,modes*width)
        for mode in range(modes):
            for y in range(modes*width):
                p=Q(1,width) if y//width==mode else Q(0)
                assert p<=modes*mu; count+=1
print('mode mixture pointwise controls:',count)
# Uniform sampler barrier: tag=0 exactly 1 witness, tag=1 has #SAT(A)*2^t witnesses.
for satcount in range(17):
    for t in range(9):
        u=Q(satcount*(1<<t),1+satcount*(1<<t))
        assert (u==0)==(satcount==0)
        if satcount and t>=2:assert u-Q(1,6)>Q(1,2)
print('padding counts:',17*9)
# Subset mode reduction: exhaustive conditional hidden-index counting, and random
# adversarial subset-output distributions that achieve the domination bound.
from itertools import combinations
subsets=0; challenge_checks=0
for m in range(2,10):
    k=m//2; tags=list(combinations(range(m),k)); B=len(tags)
    for start in tags:
        rest=set(range(m))-set(start)
        for end in tags:
            hits=sum(i in end for i in rest)
            assert hits==len(set(end)-set(start))
            if end!=start: assert hits>=1
            else: assert hits==0
            challenge_checks+=len(rest)
    for C in (1, min(2,B), max(1,B//2)):
        # For each start, put maximum allowed mass C/B on same-tag and spread
        # the remainder on other tags. The reference law is uniform tags.
        if B==1:continue
        stay=Q(C,B); leave=Q(1)-stay
        assert leave/(B-1)<=Q(C,B)
        success=Q(0)
        for start in tags:
            for end in tags:
                if end!=start:success+=leave/(B-1)*Q(len(set(end)-set(start)),m-k)/B
                subsets+=1
        assert success>=(1-Q(C,B))/(m-k)
print('hidden challenge placement controls:',challenge_checks,'dominated subset mode terms:',subsets)
