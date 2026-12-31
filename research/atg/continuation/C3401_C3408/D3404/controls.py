"""Actual parsed native search-machine rows: reconstruct live grid field bits and freeze."""
from pathlib import Path
import sys, random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(3404)
live=freeze=checks=0
for seed in range(90):
    q=1+seed%5; T=q+3; F=tuple(rng.randrange(2) for _ in range(seed%11))
    rows=[N.Row(s+1,tuple(rng.randrange(3) for _ in range(6))) for s in range(q) for _ in range(36)]
    code=N.serialize(rows,q,2); parsed=N.parse(code,2); assert parsed is not None
    def row(s,a,w):return parsed[1][N.scan_index(s,a,w)]
    M=N.Machine(F,2,q,row)
    Z=T+1;QS=q+2;HB=QS+len(F)+2;CB=HB+2*Z;OB=CB+4*Z;size=OB+2*Z
    def frame():
        r=list(Q.hot(q+2,M.s))+list(Q.hot(len(F)+2,M.h))
        for p in M.head:r.extend(Q.hot(Z,p))
        for C in M.tapes:
            for p in range(Z):r.extend(Q.be(C.get(p,0),2))
        r.extend(Q.hot(Z,len(M.out)));r.extend(M.out);r.extend([0]*(Z-len(M.out)))
        assert len(r)==size;return r
    for i in range(T):
        old=frame();p=list(M.head);h=M.h;l=len(M.out);s=M.s
        if s>=q:
            M.step();assert frame()==old;freeze+=1
        else:
            a=N.read_input(F,h);w=tuple(t.get(k,0) for t,k in zip(M.tapes,p));r=row(s,a,w)
            wr=r.actions[:2];mv=r.actions[3:5];act=r.actions[5];np=[N.move(p[j],mv[j]) for j in range(2)]
            nh=min(len(F)+1,N.move(h,r.actions[2]));nl=l+(act!=0)
            bits=[]
            for off in range(size):
                v=(off==r.dest or off==QS+nh)
                if HB<=off<CB:
                    j,x=divmod(off-HB,Z);v=(x==np[j])
                elif CB<=off<OB:
                    jp,z=divmod(off-CB,2);j,x=divmod(jp,Z)
                    v=Q.be(wr[j],2)[z] if x==p[j] else old[off]
                elif OB<=off<OB+Z:v=off==OB+nl
                elif OB+Z<=off:
                    j=off-(OB+Z);v=(j<l and old[off]) or (j==l and act==2)
                bits.append(int(v))
            M.step();assert frame()==bits
            live+=1;checks+=size
print('actual parsed physical search rows',90,'live patches',live,'frozen rows',freeze,'individual live field bits',checks)
