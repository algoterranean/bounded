"""PI-13 finite encoding and omitted prefix controls. No timed interpreter."""
from pathlib import Path
import json, sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf, word, V, pair
from itertools import product
stats = []
for q in [2,3,4,7,10,16]:
    k=q.bit_length()
    d=3*k
    def tag(z):
        return cnf([[1,-1] if b=='0' else [-1,1] for b in word(z,d)])
    # Model a fixed, incomplete enumeration of candidate tag prefixes.
    forbidden={tag((5*j+1) % (1<<d)) for j in range(2*q)}
    z=next(j for j in range(1<<d) if tag(j) not in forbidden)
    for pad in (q,k*k):
        n=24*(d+pad)+3*k*(k+1)//2+12*k
        data=[]
        for i in range(q+1):
            a=word(i,k)
            F=tag(z)+cnf([[1,-1]]*pad+[[j if b=='1' else -j] for j,b in enumerate(a,1)])
            assert len(F)==n and F[:24*d] not in forbidden
            assert [word(x,k) for x in range(1<<k) if V(F,word(x,k))]==[a]
            y=pair(F,a)
            assert y[2*n+1:]==a
            data.append((F,a))
        for j in range(q+1):
            palette={a for F,a in data[:j]}
            assert next(i for i,(F,a) in enumerate(data) if a not in palette)==j
        if q<=7:
            for mask in product([0,1],repeat=q+1):
                if sum(mask)<=q:
                    palette={p[1] for p,b in zip(data,mask) if b}
                    assert any(a not in palette for F,a in data)
        stats.append(dict(q=q,padding=pad,n=n,tag=z))
print(json.dumps(stats,indent=2))
