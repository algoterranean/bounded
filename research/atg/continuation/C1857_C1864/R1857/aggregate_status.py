"""Finite real-signature / marked raw fixtures; not a cryptographic hardness test."""
from pathlib import Path
import importlib.util,sys,random
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
src=Path(__file__).resolve().parents[2]/"C1505_C1512"/"A1510"/"closure2sat.py"
sp=importlib.util.spec_from_file_location("r1857_pinned",src)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
rng=random.Random(1857)
def encode(c):return A.encode(tuple(c))
def width(c):return 1+max((i for d in c for i,_ in d),default=-1)
def msg(raw):return b'ATG-R1857/raw/'+bytes(raw)
def tag(i):
    return (((0,1),),((i+1,0),(i+1,1)))
def or_raw(cnfs):
    n=len(cnfs);cur=n;offs=[];cs=[tuple((i,1) for i in range(n))]
    for i,g in enumerate(cnfs):
        v=width(g);offs.append((cur,v))
        for c in g:cs.append(((i,0),)+tuple((cur+j,b) for j,b in c))
        cs.append(((cur+v-1,0),(cur+v-1,1))) # ensure actual width reaches packed section
        cur+=v
    return encode(cs),offs,cur
fresh=signchecks=orchecks=rawbits=0
for _ in range(75):
    n=rng.randrange(4,16);q=rng.randrange(n) # fewer prefix signatures than distinct tags
    cs=[tag(i) for i in range(n)]
    raws=[encode(c) for c in cs]
    assert len(set(raws))==n
    key=Ed25519PrivateKey.generate();pk=key.public_key()
    prefix=rng.sample(range(n),q)
    signed=[(raws[i],key.sign(msg(raws[i]))) for i in prefix]
    G,offs,N=or_raw(cs)
    sigG=key.sign(msg(G));pk.verify(sigG,msg(G));signchecks+=1
    # Actual nonstandard-model argument uses only first prefix-count+1 standard indices.
    issued={r for r,s in signed}|{G}
    j=next(i for i in range(q+1) if raws[i] not in issued)
    assert j not in prefix;fresh+=1
    for r,s in signed:pk.verify(s,msg(r));signchecks+=1
    # Lift actual ambient witnesses (the intended protected model omits J, NOT ambient unsat).
    for i,g in enumerate(cs):
        w=[0]*N;w[i]=1;off,v=offs[i];w[off]=1
        assert A.verify(G,A.mark(w))
        actual=next(j for j in range(n) if w[j])
        assert actual==i
        off,v=offs[actual];sub=w[off:off+v]
        assert A.verify(raws[actual],A.mark(sub)) and sub[0]==1
        orchecks+=1
    rawbits+=len(G)
print('actual raw signature/aggregate fixtures',75,'verified signatures',signchecks,'fresh-prefix choices',fresh,'actual OR witness lifts/projections',orchecks,'aggregate raw bits',rawbits)

# Toy many-to-one map over 4 bits; not hard.
def f(x):return (x*x+3*x+5)%16
def pre_formula(y):
    cs=[]
    for x in range(16):
        if f(x)!=y:cs.append(tuple((j,1-(x>>j&1)) for j in range(4)))
    if not cs:cs=[((3,0),(3,1))]
    return encode(cs)
seen=hidden=abort=success=pre_val=0
for _ in range(500):
    n=rng.randrange(8,25);m=rng.randrange(0,n)
    secrets=[rng.randrange(16) for i in range(n)]
    pub=[f(x) for x in secrets];forms=[pre_formula(y) for y in pub]
    packed=[A.mark(tuple(x>>j&1 for j in range(4))) for x in secrets]
    # A deterministic adaptive query rule depending on earlier answers and public list.
    def transcript(I=None):
        state=sum(pub);out=[]
        for t in range(m):
            j=(state+7*t+pub[t%n])%n
            if j==I:return out,True
            a=secrets[j];out.append((j,a));state=(5*state+2*a+pub[j])%137
        return out,False
    trace,ab=transcript();assert not ab
    U={j for j,a in trace}
    for j in range(n):assert A.verify(forms[j],packed[j]);pre_val+=1
    for I in range(n):
        tr,ab=transcript(I);hidden+=1
        if I in U:
            assert ab;abort+=1
        else:
            assert not ab and tr==trace
            ex=sum(b<<j for j,b in enumerate(packed[I][:-1]))
            assert f(ex)==pub[I]
            success+=1
    assert n-len(U)>=n-m
    seen+=1
print('actual toy preimage schedules',seen,'actual raw positive witness checks',pre_val,'hidden-index simulations',hidden,'abort',abort,'unqueried target valid inversions',success)
# Max attained cardinality and adjacent failure check in finite explicit set.
count=0;boundaries=0
for n in range(1,9):
    for mask in range(1<<n):
        attainable=[s for s in range(1<<n) if not(s&~mask)]
        k=max(s.bit_count() for s in attainable)
        assert k==mask.bit_count()
        best=next(s for s in attainable if s.bit_count()==k)
        assert best==mask # all positives covered
        assert all(s.bit_count()!=k+1 for s in attainable)
        boundaries+=1
        for s in attainable:
            for i in range(n):
                if mask>>i&1 and not(s>>i&1):
                    assert s|(1<<i) in attainable and (s|(1<<i)).bit_count()==s.bit_count()+1
                    count+=1
print('finite maximal subset boundaries',boundaries,'single-add extension identities',count)
