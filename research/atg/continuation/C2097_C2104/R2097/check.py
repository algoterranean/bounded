from pathlib import Path
import itertools,random,sys,importlib.util
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
rng=random.Random(2097)
def bits(mask,n):return tuple((mask>>i)&1 for i in range(n))
def dot(a,b):return (a&b).bit_count()%2
def norm(C):
    out=[]
    for c in C:
        s=set(c)
        if any((i,1-v) in s for i,v in s):continue
        out.append(tuple(sorted(s)))
    return tuple(sorted(set(out)))
def support(C):return sorted({i for c in C for i,_ in c})
def holds(C,v):return all(any(((v>>i)&1)==b for i,b in c) for c in C)
def obs(A,b,v):return sum((dot(r,v)^((b>>i)&1))<<i for i,r in enumerate(A))
def xorRows(A,lam):
    x=0
    for i,r in enumerate(A):
        if (lam>>i)&1:x^=r
    return x
def inconsistent(E):
    piv={}
    for m,b in E:
        while m:
            j=m.bit_length()-1
            if j in piv:m^=piv[j][0];b^=piv[j][1]
            else:piv[j]=(m,b);break
        if not m and b:return True
    return False
def solve(E,n):
    piv={}
    for m,b in E:
        while m:
            j=m.bit_length()-1
            if j in piv:m^=piv[j][0];b^=piv[j][1]
            else:piv[j]=(m,b);break
        if not m and b:return None
    v=0
    for j in sorted(piv):
        m,b=piv[j]
        val=b^dot(m^(1<<j),v)
        v|=val<<j
    assert all(dot(m,v)==b for m,b in E) and v<(1<<n)
    return v
def localCert(K,C,D=None):
    neg=[(m,1-rhs) for m,rhs in C]
    if inconsistent(K+neg):return 'direct'
    if D is not None and all(inconsistent(K+neg+[l]) for l in D):return 'antecedent'
    return None
fixtures=fullchecks=projectchecks=lifts=localchecks=direct=ante=reject=transport=0
for trial in range(100):
    d=rng.randrange(3,9);s=rng.randrange(1,d);k=rng.randrange(1,5)
    base=[]
    for _ in range(rng.randrange(1,5)):
        base.append(tuple((rng.randrange(s),rng.randrange(2)) for _ in range(rng.randrange(1,4))))
    pad=((d-1,0),(d-1,1))
    C=tuple(base)+tuple(base[:1])+(pad,)*3
    f=raw.encode(C);N=norm(raw.parse(f));I=support(N)
    assert raw.width(raw.parse(f))==d
    activeMask=sum(1<<i for i in I);unusedMask=((1<<d)-1)^activeMask
    A=[rng.randrange(1<<d) for _ in range(k)];b=rng.randrange(1<<k)
    L=[lam for lam in range(1<<k) if xorRows(A,lam)&unusedMask==0]
    full=set()
    for v in range(1<<d):
        q=raw.verify(f,raw.mark(bits(v,d)));assert q==holds(N,v);fullchecks+=1
        if q:
            x=sum(((v>>j)&1)<<i for i,j in enumerate(I));z=obs(A,b,v)
            full.add((x,z))
    K=[]
    for lam in L:
        r=xorRows(A,lam)
        activeRow=sum(((r>>j)&1)<<i for i,j in enumerate(I))
        K.append((activeRow|(lam<<len(I)),dot(lam,b)))
    compact=set();validY=[]
    for x,z in itertools.product(range(1<<len(I)),range(1<<k)):
        xfull=sum(((x>>i)&1)<<j for i,j in enumerate(I))
        y=x|(z<<len(I))
        compat=all(dot(m,y)==r for m,r in K)
        ok=holds(N,xfull) and compat
        projectchecks+=1
        if ok:
            compact.add((x,z));validY.append(y)
            E=[(row&unusedMask,((z^b)>>i&1)^dot(row&activeMask,xfull)) for i,row in enumerate(A)]
            u=solve(E,d);assert u is not None and not u&activeMask
            v=xfull|u
            assert raw.verify(f,raw.mark(bits(v,d))) and obs(A,b,v)==z
            lifts+=1
    assert compact==full;fixtures+=1
    Ncompact=[[(1<<I.index(j),rhs) for j,rhs in c] for c in N]
    # Random sound local affine certificates; accepted checks must imply clause.
    for _ in range(12):
        C3=[(rng.randrange(1<<(len(I)+k)),rng.randrange(2)) for _ in range(rng.randrange(1,4))]
        D=rng.choice(Ncompact) if Ncompact else None
        h=localCert(K,C3,D);localchecks+=1
        if h:
            assert all(any(dot(m,y)==rhs for m,rhs in C3) for y in validY)
            direct+=h=='direct';ante+=h=='antecedent'
        else:reject+=1
    # Guaranteed complete two-leaf transport: output assignment is x,z0;
    # final clauses copy N2 plus force the leaf's z0. Actual raw padded.
    z0mask=1<<len(I)
    for leaf in [0,1]:
        KL=K+[(z0mask,leaf)]
        for D in Ncompact:
            assert localCert(KL,D,D)
        assert localCert(KL,[(z0mask,leaf)])=='direct'
        F3=raw.encode(tuple(tuple((I.index(j),rhs) for j,rhs in c) for c in N)+(((len(I),leaf),),)+(((len(I)+2,0),(len(I)+2,1)),)*4)
        for y in validY:
            if dot(z0mask,y)!=leaf:continue
            candidate=bits(y,len(I))+(leaf,0,0)
            assert raw.verify(F3,raw.mark(candidate))
            transport+=1
# Concrete asymptotic padding: same 2-bit compact relation x0=1,z=0;
# actual wide matrices have one parity observation over all unused bits.
sizes=[]
J=raw.encode((((0,1),),((1,0),)))
for d in [16,64,256,512]:
    pad=((d-1,0),(d-1,1))
    F2=raw.encode((((0,1),),)+(pad,)*(d//4))
    for z in [0,1]:
        full=(1|(z<<1))
        assert raw.verify(F2,raw.mark(bits(full,d)))
        assert dot(((1<<d)-1)^1,full)==z
        base=(((0,1),),) if z==0 else (((0,1),),((0,0),))
        F3=raw.encode(base*d+(pad,)*(d//4))
        # Base SAT iff z=0; compact choice controls lifted actual witness.
        assert (z==0)==raw.verify(J,raw.mark((1,z)))
        if z==0: assert raw.verify(F3,raw.mark(bits(1,d)))
        else:assert not holds(norm(raw.parse(F3)),0) and not holds(norm(raw.parse(F3)),1)
    sizes.append((len(F2),len(F3),len(J)))
print('actual raw affine fixtures',fixtures,'full assignment checks',fullchecks,'compact projection checks',projectchecks,'actual lifts',lifts)
print('local affine clause checks',localchecks,'direct',direct,'single-antecedent',ante,'not certified',reject,'actual transport leaf witnesses',transport)
print('padding (F2,F3,compact J) bit sizes',sizes)
