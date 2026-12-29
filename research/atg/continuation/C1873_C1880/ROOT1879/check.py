from itertools import product
from random import Random

def sat_witnesses(F, n):
    return [x for x in product((0,1), repeat=n)
            if all(any(bool(x[abs(l)-1]) == (l>0) for l in C) for C in F)]

def checked_record(F,n,r):
    tag,payload=r
    if tag: return len(payload)==n and all(any(bool(payload[abs(l)-1])==(l>0) for l in C) for C in F)
    return len(payload)==2**n and all(0<=c<len(F) and all(bool(x[abs(l)-1])!=(l>0) for l in F[c])
        for x,c in zip(product((0,1),repeat=n),payload))

def certify(F,n):
    W=sat_witnesses(F,n)
    return (1,W[0]) if W else (0,tuple(next(i for i,C in enumerate(F) if all(bool(x[abs(l)-1])!=(l>0) for l in C))
                                           for x in product((0,1),repeat=n)))

def edge(bits):
    return next((i for i in range(len(bits)-1) if bits[i] and not bits[i+1]),None)

def ancestor(t):
    return [t >> i for i in range(t.bit_length(),-1,-1)]

rng=Random(1879)
records=prefixes=bitchecks=ancestors=subsets=0
# Exhaustively verify scan on all small explicit masks, including empty/constant.
for n in range(13):
    for b in product((0,1),repeat=n):
        i=edge(b)
        if i is not None: assert b[i:i+2]==(1,0)
        if b and b[0] and not b[-1]: assert i is not None
        bitchecks+=1
for _ in range(250):
    n=3
    roster=[]
    for j in range(rng.randrange(12)):
        F=[tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for k in range(rng.randrange(4)))
           for _ in range(rng.randrange(9))]
        roster.append(F)
    pack=[]
    for j,F in enumerate(roster):
        r=certify(F,n)
        assert checked_record(F,n,r)
        pack.append(r)
        assert all(checked_record(G,n,s) for G,s in zip(roster[:j+1],pack))
        records+=1;prefixes+=1
    mask=[r[0] for r in pack]
    assert mask==[bool(sat_witnesses(F,n)) for F in roster]
    incl={i for i,r in enumerate(pack) if r[0]}
    # Inclusion maximality: every subset of true positive indices except full
    # has an actual omitted witness that can be inserted.
    for flags in product((0,1),repeat=len(incl)):
        ss={i for i,b in zip(sorted(incl),flags) if b}
        extensible=any(checked_record(roster[i],n,pack[i]) for i in incl-ss)
        assert extensible==(ss!=incl)
        subsets+=1
for _ in range(500):
    t=rng.getrandbits(rng.randrange(250))
    a=ancestor(t)
    assert a[0]==0 and a[-1]==t and len(a)==t.bit_length()+1
    assert all(x==y//2 for x,y in zip(a,a[1:]))
    bits=[rng.randrange(2) for _ in a]
    if len(bits)>1:
        bits[0],bits[-1]=1,0
        i=edge(bits); assert i is not None and a[i]==a[i+1]//2
    ancestors+=1
print('PASS',records,'genuine raw sign records;',prefixes,'prefix extensions;',bitchecks,'explicit masks;',subsets,'witnessed subsets;',ancestors,'ancestor rosters')
