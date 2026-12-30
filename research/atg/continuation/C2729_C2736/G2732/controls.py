"""Literal historical packed NAND restriction, malformed-source safety,
selector menu transport and exact scaled clock/gate budget controls."""
from pathlib import Path
import sys,ast,random
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2673_C2680/D2674'))
from finite_state import *
from arith_compiler import *
# historical byte verifier assumes legal: use actual numeric total decoder
from compiler import physical
rng=random.Random(2732)
def pack(N,rows):
    G=len(rows);w=(N+G).bit_length()
    return sum(p<<(w*(2*j+i)) for j,row in enumerate(rows) for i,p in enumerate(row))
def restrict(Nold,Gold,rows,Nnew,Gnew,ell,selector):
    d=DAG(Nnew);z,o=d.consts();base=Nnew+3
    def mp(p,j):
        if p<Nold:
            if p<ell:return p
            return o if selector>>(p-ell)&1 else z
        return base+p-Nold if p<Nold+j else z
    for j,(a,b) in enumerate(rows):out=d.nand(mp(a,j),mp(b,j))
    assert len(d.rows)==Gold+3 and len(d.rows)+2<=Gnew
    return d,out

def padded_code(d,out,G):
    p=d.clone();missing=G-len(p.rows);assert missing>=2
    if missing%2:
        a=p.neg(out);b=p.nand(out,a);out=p.nand(a,b);missing-=3
    for _ in range(missing//2):out=p.neg(p.neg(out))
    assert out==p.n+G-1 and len(p.rows)==G
    return p.pack(G)

checks=0; malformed=0
for Nold,Gold,Nnew,Gnew,ell,L in [(8,5,6,12,3,4),(12,9,9,17,4,4),(16,17,12,25,5,8),(24,31,16,40,6,8)]:
    assert ell+(L-1).bit_length()<=Nold
    w=(Nold+Gold).bit_length()
    for _ in range(25):
        rows=[]
        for j in range(Gold):
            if rng.random()<0.5:
                row=(rng.randrange(1<<w),rng.randrange(1<<w));malformed+=any(p>=Nold+j for p in row)
            else:row=(rng.randrange(Nold+j),rng.randrange(Nold+j))
            rows.append(row)
        c=pack(Nold,rows)
        for selector in range(L):
            d,o=restrict(Nold,Gold,rows,Nnew,Gnew,ell,selector)
            cp=padded_code(d,o,Gnew)
            for x in range(1<<ell):
                assert physical(Nnew,Gnew,cp,x)==physical(Nold,Gold,c,(selector<<ell)|x)
                checks+=1
print('actual physical restricted prefix comparisons',checks,'malformed original rows',malformed,flush=True)

# Independently synthesize a true selector concatenation of several actual
# small compact NAND table functions, then restrict. Last/source zeros real.
Nold,ell=32,4
parts=[]
for _ in range(7):
    a=DAG(Nold);z,o=a.consts();v=rng.randrange(ell)
    for j in range(4):v=a.nand(v,rng.randrange(ell))
    parts.append((a,v))
d=DAG(Nold);z,o=const_pair(d);out=z
for j,(a,v) in enumerate(parts):
    h=copy_remap(d,a,list(range(Nold)),v)
    guard=guard_eq(d,list(range(ell,ell+3)),j,z,o)
    out=d.bor(out,d.band(guard,h))
Gsmall=len(d.rows);Gbig=Gsmall+7;Nnew=16
c=d.pack(Gsmall)
for i,(a,v) in enumerate(parts):
    t,o=restrict(Nold,Gsmall,d.rows,Nnew,Gbig,ell,i);cp=padded_code(t,o,Gbig)
    for x in range(1<<ell):
        assert physical(Nnew,Gbig,cp,x)==physical(Nold,Gsmall,c,(i<<ell)|x)==physical(Nold,len(a.rows),a.pack(len(a.rows)),x)
for x in range(1<<ell):assert physical(Nold,Gsmall,c,(7<<ell)|x)==0
print('actual selector concat source parts',len(parts),'combined gates',Gsmall,'restricted exact padded gates',Gbig,'rows',128,flush=True)

# Scaled power-of-two budget proof checked by exact integer exponents.
scaled=0
for k in range(2,12):
  for kp in range(1,k):
    for d0 in range(5):
      if kp*(1+d0)>=k:continue
      A=k+1+d0;C=kp+1;s=5
      for rp in range(10,260):
        if (k*C-kp*A)*rp<k*(s+A)+2*A:continue
        r=(C*rp-s)//A
        assert A*r+s<=C*rp and k*r>=kp*rp+2
        # menu length <=2^s N^d0, combined domain actual length <=M';
        # budget inequality recovered using integer gate powers exactly.
        N=1<<r;Np=1<<rp;L=(1<<s)*N**d0
        assert L*N**(k+1)<=Np**(kp+1)
        assert Np**kp+5<=N**k
        scaled+=1
print('exact scaled width and padding checks',scaled)
