"""Dense complement of bounded-rank affine flats; exact finite controls."""
from branch_controls import *
def normalize(n,eqs):
    aug=[a|(b<<n) for a,b in eqs]
    r=0
    for j in range(n):
        k=next((i for i in range(r,len(aug)) if aug[i]>>j&1),None)
        if k is None:continue
        aug[r],aug[k]=aug[k],aug[r]
        for i in range(len(aug)):
            if i!=r and aug[i]>>j&1:aug[i]^=aug[r]
        r+=1
    mask=(1<<n)-1
    if any((z&mask)==0 and z>>n for z in aug):return None
    return [(z&mask,z>>n) for z in aug if z&mask]
def rk(n,rows):
    return len(normalize(n,[(u,0) for u in rows]))
def is_good(x,flats):
    return all(not all(parity(x&a)==b for a,b in F) for F in flats)

nodes=rankdrops=prunes=0
def find(n,flats,delta,k):
    global nodes,rankdrops,prunes
    nodes+=1
    canon=[]
    for F in flats:
        row=normalize(n,F)
        if row is None:continue
        if not row:return None
        assert len(row)<=k
        canon.append(row)
    if not canon:return 0
    U=[];mass=Fraction(1)
    for F in canon:
        rows=[a for a,b in F]
        if rk(n,U+rows)==len(U)+len(rows):
            U+=rows
            mass*=1-Fraction(1,1<<len(rows))
            if mass<delta:
                prunes+=1
                return None
    assert U and len(U)==rk(n,U)
    for z in product((0,1),repeat=len(U)):
        x0,ker=solve_aff(U,list(z),n)
        restricted=[]; impossible=False
        for F in canon:
            E=[(sum(parity(v&a)<<j for j,v in enumerate(ker)),b^parity(x0&a)) for a,b in F]
            E=normalize(len(ker),E)
            if E is None:continue
            if not E:impossible=True;break
            assert len(E)<len(F)
            rankdrops+=1
            restricted.append(E)
        if impossible:continue
        w=find(len(ker),restricted,delta,k-1)
        if w is not None:
            x=apply(x0,ker,w)
            assert is_good(x,flats)
            return x
    return None

def raw(n,x,flats):
    W=list(bits(x,n));F=[((i,0),(i,1)) for i in range(n)]
    for equations in flats:
        cl=[]
        for mask,b in equations:
            a=len(W);W.append(0);F.append(((a,0),))
            for i in range(n):
                if mask>>i&1:
                    z=len(W);W.append(W[a]^W[i]);F+=xor_cl(a,i,z);a=z
            cl.append((a,1-b))
        F.append(tuple(cl))
    return tuple(F),tuple(W)
instances=guaranteed=hits=rawchecks=0
for n in range(2,7):
    for t in range(25):
        k=1+t%3
        flats=[[(rng.randrange(1,1<<n),rng.randrange(2)) for _ in range(k)] for _ in range(t%8)]
        good=[x for x in range(1<<n) if is_good(x,flats)]
        delta=Fraction(1,8)
        x=find(n,flats,delta,k)
        if Fraction(len(good),1<<n)>=delta:
            assert x is not None;guaranteed+=1
        if x is not None:
            assert x in good
            F,W=raw(n,x,flats)
            assert val(F,W);rawchecks+=1;hits+=1
        instances+=1
# actual independent rank-one forbidden flat family should be pruned
assert find(12,[[(1<<i,1)] for i in range(12)],Fraction(1,8),1) is None
print("dense affine-flat solver instances",instances,"guaranteed density",guaranteed,"hits",hits)
print("recursion nodes",nodes,"strict restricted flat rank drops",rankdrops,"low-density prunes",prunes)
print("actual historical marked raw hit checks",rawchecks)
