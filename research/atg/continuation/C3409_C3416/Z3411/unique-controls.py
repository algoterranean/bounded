"""Independent native complete represented histories with different suffix defaults."""
from pathlib import Path
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(34111)
counts=[0,0,0]
for seed in range(64):
    q=seed%6+1; T=q+3; F=tuple(rng.randrange(2) for _ in range(seed%11))
    code=N.serialize([N.Row(s+1,tuple(rng.randrange(3) for _ in range(6))) for s in range(q) for _ in range(36)],q,2)
    P=N.parse(code,2);assert P is not None
    step=lambda s,a,w:P[1][N.scan_index(s,a,w)]
    def encode(m):
        d=list(Q.hot(q+2,m.s))+list(Q.hot(len(F)+2,m.h))
        for p in m.head:d+=list(Q.hot(T+1,p))
        for tape in m.tapes:
            for p in range(T+1):d+=list(Q.be(tape.get(p,0),2))
        return bytes(d+list(Q.hot(T+1,len(m.out)))+m.out+[0]*(T+1-len(m.out)))
    a=N.Machine(F,2,q,step);b=N.Machine(F,2,q,step)
    first=encode(a);L=len(first)
    rank=bytes(x for j in range(q+2) for x in Q.be(j,N.width(q)))
    R0=len(rank)
    X=bytearray(rank+first+bytes(rng.randrange(2) for _ in range(T*L))+b'\x01')
    Y=bytearray(rank+first+bytes(rng.randrange(2) for _ in range(T*L))+b'\x01')
    assert X!=Y
    for i in range(T):
        a.step();b.step()
        X[R0+(i+1)*L:R0+(i+2)*L]=encode(a)
        Y[R0+(i+1)*L:R0+(i+2)*L]=encode(b)
        assert X[:R0+(i+2)*L]==Y[:R0+(i+2)*L]
        counts[1]+=1;counts[2]+=R0+(i+2)*L
    assert X==Y
    counts[0]+=1
print('actual native independent same-code history pairs',counts[0],
      'successor row comparisons',counts[1],'same prefix bits',counts[2])
