from pathlib import Path
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import importlib.util,sys,random
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('g1838raw',p);P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1838)
def dot(a,b):return sum(x*y for x,y in zip(a,b))%2
def basis(rows,n):
    M=[list(a) for a in rows];piv=[];r=0
    for j in range(n):
        i=next((i for i in range(r,len(M)) if M[i][j]),None)
        if i is None:continue
        M[r],M[i]=M[i],M[r]
        for i in range(len(M)):
            if i!=r and M[i][j]:M[i]=[a^b for a,b in zip(M[i],M[r])]
        piv.append(j);r+=1
    return M[:len(piv)],piv
def reduce(q,V,piv):
    q=list(q)
    for r,j in zip(V,piv):
        if q[j]:q=[a^b for a,b in zip(q,r)]
    return tuple(q)
def check(C,m):return all(any(m[i] for i in row) for row in C)
def compile(C,n):return P.encode(tuple(tuple((i,1) for i in row) for row in C)+tuple(((i,0),(i,1)) for i in range(n)))
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
keys=[P.encode(((((i,1),)),(((i,0),)))) for i in range(12)]
msgs=[repr(k).encode()+b'/nonce/' + bytes([i])*16 for i,k in enumerate(keys)]
sigs=[sk.sign(m) for m in msgs]
instances=norms=full=0
for _ in range(400):
    n=rng.randrange(3,10);t=rng.randrange(1,5)
    C=[tuple(rng.sample(range(n),rng.randrange(1,n+1))) for _ in range(rng.randrange(1,6))]
    raw=compile(C,n)
    active=[rng.randrange(2) for i in range(n)]
    if not check(C,active):continue
    M=[[rng.randrange(2) for i in range(n)] for j in range(t)]
    cols=list(zip(*M));R=[]
    for i in range(n):
        if not active[i]:continue
        unused=[int(active[j] and j not in R+[i]) for j in range(n)]
        if check(C,unused) and len(basis([cols[j] for j in R+[i]],t)[1])>len(R):R.append(i)
    V,piv=basis([cols[j] for j in R],t)
    base=[int(active[i] and i not in R) for i in range(n)]
    assert check(C,base) and P.verify(raw,P.mark(tuple(base)))
    for i in range(n):
        if active[i] and i not in R:
            test=[int(active[j] and j not in R+[i]) for j in range(n)]
            assert not check(C,test) or len(basis([cols[j] for j in R+[i]],t)[1])==len(R)
    profiles=set()
    for g in product([0,1],repeat=t):
        q=[dot(row,base)^x for row,x in zip(M,g)];target=reduce(q,V,piv)
        for z in product([0,1],repeat=len(R)):
            m=base[:]
            for i,b in zip(R,z):m[i]=b
            if tuple(dot(row,m)^x for row,x in zip(M,g))==target:break
        else:raise AssertionError('normalization missing')
        assert check(C,m) and P.verify(raw,P.mark(tuple(m)))
        for i,b in enumerate(m):
            if b:assert active[i];pk.verify(sigs[i],msgs[i])
        profiles.add(target);norms+=1
        if len(piv)==t:assert not any(target);full+=1
    assert len(profiles)==2**(t-len(piv));instances+=1
sat=assign=0
for _ in range(450):
    n=rng.randrange(1,6)
    H=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,5))) for j in range(rng.randrange(1,9))]
    C=[(2*i,2*i+1) for i in range(n)]+[tuple(2*i+(1-pos) for i,pos in row) for row in H]
    F=compile(C,2*n);assert P.verify(F,P.mark((1,)*(2*n)))
    count=0
    for v in product([0,1],repeat=n):
        m=tuple(b for x in v for b in (x,1-x))
        actual=all(any(v[i]==pos for i,pos in row) for row in H)
        assert P.verify(F,P.mark(m))==actual
        count+=actual;assign+=1
    assert (count>0)==any(check(C,m) and all(m[2*i]^m[2*i+1] for i in range(n)) for m in product([0,1],repeat=2*n))
    sat+=1
print(f'{instances} genuine active-mask reserve fixtures, {norms} normalized marked masks + real signature checks ({full} full gauge); {sat} exact target SAT reductions, {assign} marked assignment controls')
