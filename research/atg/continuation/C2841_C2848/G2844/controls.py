"""Actual forced-interpolant source and varying balanced-partition cancellation controls."""
from pathlib import Path
import itertools,random
P=Path(__file__).resolve().parents[2]/'C2793_C2800/G2796/controls.py'
ns={'__file__':str(P)}
exec(P.read_text(),ns)
cols,n,r,synd,all_words,rank,ev=(ns[s] for s in ('cols','n','r','synd','all_words','rank','ev'))
words=all_words(n)
positive={x for x in words if ev(x)[1]}
negative=set(words)-positive
N=len(positive)
assert N==2**(n-rank(cols))
M=0;checks=0
for sz in range((n+2)//3,2*n//3+1):
    for S in itertools.combinations(range(n),sz):
        T=tuple(i for i in range(n) if i not in S)
        left,right=[cols[i] for i in S],[cols[i] for i in T]
        A,B=all_words(len(S)),all_words(len(T))
        m=2**(n-rank(left)-rank(right));M=max(M,m)
        # exact all rectangles for square case; sampled for unequal cuts.
        si=[synd(left,a) for a in A];sj=[synd(right,b) for b in B]
        def counts(ss,mask):
            c=[0]*(1<<r)
            for j,s in enumerate(ss):
                if mask>>j&1:c[s]+=1
            return c
        LA=[counts(si,a) for a in range(1<<len(A))]
        LB=[counts(sj,b) for b in range(1<<len(B))]
        rng=random.Random(2844+sz+sum(S))
        pairs=itertools.product(LA,LB) if sz==n//2 else ((rng.choice(LA),rng.choice(LB)) for _ in range(2000))
        for aa,bb in pairs:
            pos=sum(x*y for x,y in zip(aa,bb));total=sum(aa)*sum(bb)
            assert pos**2<=m*total
            assert max((x*y for x,y in zip(aa,bb)),default=0)<=m
            if pos==total:assert pos<=m
            checks+=1
print('exact multi-cut rectangle bound:',checks,'rectangles, N',N,'M',M)
# Actual signed Walsh factorization of native forced interpolant; each term
# chooses a separate balanced cut. Mod p weights are multiplicative products.
cuts=list(itertools.combinations(range(n),r))
for p in (3,5,7):
    incidence_pos=incidence_off=0;off_touch=0
    for x in words:
        terms=[]
        for y in range(1<<r):
            S=cuts[y%len(cuts)];T=[i for i in range(n) if i not in S]
            def factor(I):
                z=synd([cols[i] for i in I],[x[i] for i in I]);return -1 if (y&z).bit_count()%2 else 1
            terms.append(factor(S)*factor(T)*pow(1<<r,-1,p)%p)
        assert sum(terms)%p==int(x in positive)
        c=sum(v!=0 for v in terms)
        if x in positive:incidence_pos+=c
        else:
            incidence_off+=c;off_touch+=bool(c)
            assert c==0 or c>=2
    t=1<<r
    assert N*N<=t*M*(incidence_pos+incidence_off)
    assert N*N<=t*M*(t*N+t*off_touch)
    print('actual varying-cut modular source p',p,'terms',t,'positive incidences',incidence_pos,'negative incidences',incidence_off,'canceled distinct negatives',off_touch)
# Actual prime-power rank-one term (nonunits and zeros) over independently
# varying cuts. Check disjoint valuation partition and true-incidence bound.
rng=random.Random(2845);checks=0;nonrect=0
for p in (2,3,5):
    for prec in (2,3):
        mod=p**prec
        def vp(a):
            a%=mod
            if a==0:return prec
            k=0
            while a%p==0:k+=1;a//=p
            return k
        for S in cuts:
            T=[i for i in range(n) if i not in S]
            aa={a:rng.randrange(mod) for a in all_words(len(S))}
            bb={b:rng.randrange(mod) for b in all_words(len(T))}
            terms=[set() for _ in range(prec)]
            for x in words:
                a=tuple(x[i] for i in S);b=tuple(x[i] for i in T)
                jl=vp(aa[a]);jr=vp(bb[b])
                cs=[j for j in range(prec) if jl==j and jr<prec-j]
                assert (len(cs)==1)==(aa[a]*bb[b]%mod!=0)
                if cs:terms[cs[0]].add(x)
                checks+=1
            for R in terms:assert len(R&positive)**2<=M*len(R)
            nonrect+=sum(bool(R) for R in terms)>1
print('prime-power exact valuation partition',checks,'source-aligned points, multiple occupied valuation rectangles',nonrect)
