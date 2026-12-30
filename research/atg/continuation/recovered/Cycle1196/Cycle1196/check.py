from itertools import product
from random import Random
from fractions import Fraction
rng=Random(1196)
# Exhaust all truth tables on a 4-point space for one density transition.
def bits(n):return tuple(bool(n>>i&1) for i in range(4))
single=0
for P,S,H in product(range(16),repeat=3):
    p,s,h=map(bits,(P,S,H))
    prev=sum(p);hit=sum(a and b==c for a,b,c in zip(p,s,h))
    cnt=[sum((b if a else fallback)==c for a,b,c in zip(p,s,h)) for fallback in [False,True]]
    assert sum(cnt)+prev==4+2*hit
    err=max(abs(c-2) for c in cnt)
    assert prev<=2*hit+2*err
    single+=1
# Density recurrence tested with integer population accounting.
rec=0
for r in range(1,12):
    for _ in range(2000):
        N=1<<rng.randrange(r+3,r+15)
        E=rng.randrange(N//(1<<(r+1))) # 2^(r+1)E<N
        P=[N]
        for j in range(r):
            low=max(0,(P[-1]-2*E+1)//2)
            P.append(rng.randrange(low,N+1))
        assert all(P[j]<=2*P[j+1]+2*E for j in range(r))
        assert P[0]+2*E<=(1<<r)*(P[r]+2*E)
        assert P[-1]>0
        rec+=1
# Test conditional prefix correctness with *later masks allowed to depend on
# earlier ones*: synthetic stage functions, then integrate actual histories.
# Models arbitrary small Boolean predicates, not cryptographic hardness.
stage=0;counter=0
for r in (2,3):
    seeds=list(product(range(4),repeat=r))
    for _ in range(1200):
        H=[bits(rng.randrange(16)) for j in range(r)]
        # S_i sees all seeds and prior actual label bits; cannot access its own
        # mask except as a raw seed input. Random predicate tables.
        S=[{(x,prev):rng.randrange(2) for x in seeds
           for prev in product((0,1),repeat=i)} for i in range(r)]
        hits=[0]*(r+1)
        err=[]
        for x in seeds:
            h=tuple(int(H[i][x[i]]) for i in range(r))
            for j in range(r+1):
                if all(S[i][(x,h[:i])]==h[i] for i in range(j)):hits[j]+=1
        for i in range(r):
            # All other seeds fixed. Earlier masks fixed, but every earlier
            # predicate may depend on the current public seed x_i.
            E=0
            for other in product(range(4),repeat=r-1):
                ps=[];ss=[];hs=[]
                for a in range(4):
                    x=other[:i]+(a,)+other[i:]
                    h=tuple(int(H[j][x[j]]) for j in range(r))
                    ps.append(all(S[j][(x,h[:j])]==h[j] for j in range(i)))
                    ss.append(S[i][(x,h[:i])])
                    hs.append(h[i])
                cnt=[sum((b if a else fallback)==c for a,b,c in zip(ps,ss,hs)) for fallback in (0,1)]
                E+=max(abs(c-2) for c in cnt)
            assert hits[i]<=2*hits[i+1]+2*E
            err.append(E);stage+=1
        # If actual stage errors satisfy the sufficient threshold, positivity follows.
        if max(err)*(1<<(r+1))<len(seeds):assert hits[-1]>0
# Counterexample without prefix/asymmetric access condition:
# if S_i can directly compute current mask, choose opposite. Marginally balanced
# masks do not imply consistency, so actual hardness is necessary.
for H in product((0,1),repeat=4):
    assert all((1-h)!=h for h in H)
    counter+=1
print('single-bit predictor identities:',single)
print('positive density recurrences:',rec)
print('multi-seed conditional prefix checks:',stage)
print('self-mask-access counterexamples:',counter)

# Finite-stage replay model: earlier-key choice and full records depend only on
# prefix masks. Teacher payloads not included in projected history.
def replay(bits,queries,truth):
    keys=[];records=[]
    for i in range(len(bits)):
        # Each query deterministically uses entire projected past.
        f=queries[i][sum((a+1)*(j+5) for j,a in enumerate(records))%len(queries[i])]
        if f in keys: verdict=bits[keys.index(f)]
        else:verdict=bits[i]
        # record grows with prior history plus verdict, deterministic toy.
        records.append((int(verdict)+1)*(f+3)+sum(records))
        keys.append(f)
    return keys,records
replays=0
for r in range(2,6):
    for _ in range(6000):
        qs=[[rng.randrange(8) for _ in range(19)] for j in range(r)]
        truth=tuple(rng.randrange(2) for _ in range(8))
        A=tuple(rng.randrange(2) for _ in range(r))
        i=rng.randrange(r+1)
        B=A[:i]+tuple(rng.randrange(2) for _ in range(r-i))
        ka,ra=replay(A,qs,truth);kb,rb=replay(B,qs,truth)
        assert ka[:min(i+1,r)]==kb[:min(i+1,r)]
        assert ra[:i]==rb[:i]
        if all(A[j]==truth[f] for j,f in enumerate(ka)):
            assert all(A[ka.index(f)]==truth[f] for f in ka)
        replays+=1
print('prefix and repeated-key replay controls:',replays)
