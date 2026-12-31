"""Actual native search first-terminal crop, physical row stride and output lanes."""
from pathlib import Path
import sys, random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(3420);records=fields=marks=rankbits=payload=0
def snapshot(m):return m.s,m.h,tuple(m.head),tuple(dict(t) for t in m.tapes),tuple(m.out)
def width(q,n,T):return q+2+n+2+8*(T+1)
def pack(q,F,T,R):
    b=N.width(q);out=[]
    for i in range(q+2):out.extend(Q.be(i,b))
    for s,h,H,C,O in R:
        out.extend(Q.hot(q+2,s));out.extend(Q.hot(len(F)+2,h))
        for j in H:out.extend(Q.hot(T+1,j))
        for c in C:
            for p in range(T+1):out.extend(Q.be(c.get(p,0),2))
        out.extend(Q.hot(T+1,len(O)));out.extend(O);out.extend([0]*(T+1-len(O)))
    out.append(1);return out
for k in range(120):
    q=1+k%7; T=q+1+(k%8); F=tuple(rng.randrange(2) for _ in range(k%13));b=N.width(q)
    rows=[N.Row(s+1 if s+1<q else q+k%2,tuple(rng.randrange(3) for _ in range(6))) for s in range(q) for _ in range(36)]
    raw=N.serialize(rows,q,2);parsed=N.parse(raw,2);assert parsed is not None
    def row(s,a,w):return parsed[1][N.scan_index(s,a,w)]
    def history(t):
        m=N.Machine(F,2,q,row);out=[snapshot(m)]
        for _ in range(t):m.step();out.append(snapshot(m))
        return out
    oldH=history(T);z=next(i for i,h in enumerate(oldH) if h[0]>=q);assert z==q
    smallH=history(z);assert oldH[:z+1]==smallH and all(h==oldH[z] for h in oldH[z:])
    old=pack(q,F,T,oldH);small=pack(q,F,z,smallH)
    n=len(F);R=(q+2)*b;HB=q+2+n+2;ZS=z+1;TS=T+1;CBZ=HB+2*ZS;CBT=HB+2*TS;OBZ=CBZ+4*ZS;OBT=CBT+4*TS
    assert len(old)==R+(T+1)*width(q,n,T)+1 and len(small)==R+(z+1)*width(q,n,z)+1
    out=list(old[:R]);rankbits+=R
    for i in range(z+1):
        for off in range(width(q,n,z)):
            if off<HB:oldoff=off
            elif off<CBZ:
                j,p=divmod(off-HB,ZS);oldoff=HB+j*TS+p
            elif off<OBZ:
                x,r=divmod(off-CBZ,2);j,p=divmod(x,ZS);oldoff=CBT+2*(j*TS+p)+r
            elif off<OBZ+ZS:oldoff=OBT+(off-OBZ)
            else:oldoff=OBT+TS+(off-OBZ-ZS);payload+=1
            out.append(old[R+i*width(q,n,T)+oldoff]);fields+=1
    out.append(1);assert out==small;marks+=1;records+=1
print('actual native first-terminal shorter records',records,'retained field bits',fields,'rank bits',rankbits,'terminal marks',marks,'payload bits',payload)
