"""Cross-horizon comparison/crop of actual marked native search fields."""
from pathlib import Path
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(3419)
pairs=comp=bits=tail=0
for seed in range(80):
    q=seed%7+1; T=q+4; F=tuple(rng.randrange(2) for _ in range(seed%13))
    E=N.serialize([N.Row(s+1,tuple(rng.randrange(3) for _ in range(6))) for s in range(q) for _ in range(36)],q,2)
    P=N.parse(E,2);assert P is not None
    step=lambda s,a,w:P[1][N.scan_index(s,a,w)]
    rank=bytes(x for j in range(q+2) for x in Q.be(j,N.width(q)))
    A=q+2+len(F)+2
    def row(m,t):
        z=t+1
        r=list(Q.hot(q+2,m.s))+list(Q.hot(len(F)+2,m.h))
        for p in m.head:r+=list(Q.hot(z,p))
        for C in m.tapes:
            for j in range(z):r+=list(Q.be(C.get(j,0),2))
        r+=list(Q.hot(z,len(m.out)))+m.out+[0]*(z-len(m.out))
        assert len(r)==A+8*z
        return bytes(r)
    def trace(t):
        m=N.Machine(F,2,q,step);hist=[]
        for i in range(t+1):
            hist.append(row(m,t));m.step()
        return rank+b''.join(hist)+b'\x01'
    W=trace(T);d=A+8*(T+1)
    assert len(W)==len(rank)+(T+1)*d+1
    for Z in range(T+1):
        V=trace(Z);e=A+8*(Z+1);crop=bytearray(rank)
        for i in range(Z+1):
            w=W[len(rank)+i*d:len(rank)+(i+1)*d];v=V[len(rank)+i*e:len(rank)+(i+1)*e]
            out=bytearray(w[:A]);off=A
            for count,width in ((2,1),(2,2),(2,1)):
                for _ in range(count):
                    cut=(Z+1)*width;full=(T+1)*width
                    out+=w[off:off+cut]
                    # Physical head, data, and output beyond smaller
                    # horizon all stay zero at these actual prefix rows.
                    assert not any(w[off+cut:off+full]);tail+=full-cut
                    off+=full
            assert off==d and out==v;crop+=out;comp+=1;bits+=len(out)
        crop+=b'\x01'
        assert bytes(crop)==V
        pairs+=1
print("actual native cross-horizon trace pairs",pairs,"shared row comparisons",comp,
      "retained exact field bits",bits,"zero discarded tail bits",tail)
