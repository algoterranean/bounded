"""Finite physical raw-CNF calibration of a parallel witness and PIND query list.
Does not implement the hypothesized PRG, E=NE, or a proof extractor.
"""
import itertools,sys,importlib.util,functools
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2001_C2008/G2004/packed_q.py'
s=importlib.util.spec_from_file_location('pq3414',p);Q=importlib.util.module_from_spec(s);sys.modules[s.name]=Q;s.loader.exec_module(Q);N=Q.N
valchecks=rawbits=rawforms=0
@functools.lru_cache(None)
def raw_sat(n,mask):
    global valchecks,rawbits,rawforms
    U=list(itertools.product(range(2),repeat=n))
    C=[[(i,not bool(x[i])) for i in range(n)] for j,x in enumerate(U) if not(mask>>j&1)]
    C += [[(i,True),(i,False)] for i in range(n)]
    F=N.encode_formula(C);rawbits+=len(F);rawforms+=1
    actual=0
    for j,x in enumerate(U):
        if N.raw_verify(F,x):actual|=1<<j
        valchecks+=1
    assert actual==mask
    return bool(actual)

queries=seedgroups=singletons=recovered=0
for n in (1,2):
    U=list(itertools.product(range(2),repeat=n))
    for S in ([1,2,3] if n==1 else [1,3,7,9,15]):
        # Complete explicit hash list. No adaptive choice between query creation
        # and the submission phase: include each candidate's ≥1, ≥2, bit queries.
        rows=[sum(1<<j for j,w in enumerate(U) if ((sum(w[i]*(r>>i&1) for i in range(n))+(r>>n&1))%2)==0)
              for r in range(1<<(n+1))]
        batch=[]
        for k in range(1,n+2):
            for hs in itertools.product(rows,repeat=k):
                F=S
                for h in hs:F&=h
                pairmask=sum(1<<(i*len(U)+j) for i in range(len(U)) for j in range(len(U))
                             if i!=j and F>>i&1 and F>>j&1)
                bitmasks=[sum(1<<j for j,w in enumerate(U) if F>>j&1 and w[b]) for b in range(n)]
                batch.append(((n,F),(2*n,pairmask),*((n,m) for m in bitmasks)))
        # All query formulas have now been fixed before any oracle answer.
        answers=[tuple(raw_sat(*query) for query in row) for row in batch]
        queries+=sum(map(len,batch));seedgroups+=len(batch)
        choices=[a for a in answers if a[0] and not a[1]]
        assert choices
        singletons+=len(choices)
        w=tuple(int(b) for b in choices[0][2:])
        assert S>>U.index(w)&1;recovered+=1

chains=chartqueries=boundary=sharpfails=0
for a in range(1,128):
    # Explicit reverse halving chain 0,...,a; all edge lengths polynomial in |a|.
    chain=[a]
    while chain[-1]:chain.append(chain[-1]//2)
    chain.reverse()
    for chart in itertools.product((False,True),repeat=len(chain)):
        # Truth at each node is actual SAT of a width-2 raw CNF with
        # non-monotone arbitrary truth; positive witnesses depend on node.
        batch=[(2, ((1<<(x%4)) | (1<<((x+1)%4))) if b else 0) for x,b in zip(chain,chart)]
        signs=tuple(raw_sat(*r) for r in batch);assert signs==chart
        chains+=1; chartqueries+=len(batch)
        if signs[0] and not signs[-1]:
            j=next(i for i in range(len(chain)-1) if signs[i] and not signs[i+1])
            x=chain[j+1];assert x//2==chain[j] and signs[j] and not signs[j+1]
            boundary+=1
        if not all(signs):
            bad=next(i for i,b in enumerate(signs) if not b)
            assert not raw_sat(*batch[bad]);sharpfails+=1
print('unique raw formula fixtures',rawforms,'actual Val checks',valchecks,'literal raw bits',rawbits,
      'parallel NP batch queries',queries,'seed groups',seedgroups,'singleton groups',singletons,'coherent outputs',recovered,
      'halving charts',chains,'halving query entries',chartqueries,'PIND boundary',boundary,'sharp universal counterexamples',sharpfails)
