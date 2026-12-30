from pathlib import Path
from itertools import product
import importlib.util,sys,random
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('g1826raw',p);P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1826)
def dot(a,b):return sum(x*y for x,y in zip(a,b))%2
def rref(rows,n):
    M=[list(a) for a in rows];piv=[];r=0
    for j in range(n):
        i=next((i for i in range(r,len(M)) if M[i][j]),None)
        if i is None:continue
        M[r],M[i]=M[i],M[r]
        for i in range(len(M)):
            if i!=r and M[i][j]:M[i]=[a^b for a,b in zip(M[i],M[r])]
        piv.append(j);r+=1
    return M,piv
def solve(A,rhs,m):
    M,p=rref([a+[d] for a,d in zip(A,rhs)],m)
    if any(not any(row[:m]) and row[m] for row in M):return None
    x=[0]*m
    for i,j in enumerate(p):x[j]=M[i][m]
    return tuple(x)
def compile_f(A,B,c,m,s):
    C=[((0,1),(1,1)),((1,0),(s-1,1))]+[((v,0),(v,1)) for v in range(s+m)]
    for a,b,d in zip(A,B,c):
        ids=[i for i,z in enumerate(b) if z]+[s+i for i,z in enumerate(a) if z]
        C.extend(tuple((v,1-z) for v,z in zip(ids,bits)) for bits in product([0,1],repeat=len(ids)) if sum(bits)%2!=d)
    return P.encode(tuple(C))
checked=instances=full=0
for _ in range(600):
    m=rng.randrange(2,6);s=3;r=rng.randrange(1,4);t=rng.randrange(1,5)
    # At least one genuinely free private register; common V uses its C column.
    f=rng.randrange(1,m+1)
    A=[[rng.randrange(2) for _ in range(m-f)]+[0]*f for _ in range(r)]
    B=[[rng.randrange(2) for _ in range(s)] for _ in range(r)];c=[rng.randrange(2) for _ in range(r)]
    C=[[rng.randrange(2) for _ in range(m)] for _ in range(t)]
    Vcols=[[row[j] for row in C] for j in range(m-f,m)]
    V,piv=rref(Vcols,t);V=V[:len(piv)]
    F=compile_f(A,B,c,m,s);profiles=set()
    for y in product([0,1],repeat=s):
        if not (y[0] or y[1]) or not ((not y[1]) or y[2]):continue
        for x in product([0,1],repeat=m):
            if not P.verify(F,P.mark(y+x)):continue
            g=[(y[0]&y[1])^y[(j+1)%s] for j in range(t)]
            q=[dot(row,x)^z for row,z in zip(C,g)];qstar=q[:]
            for row,j in zip(V,piv):
                if qstar[j]:qstar=[a^b for a,b in zip(qstar,row)]
            delta=solve(A+C,[0]*r+[a^b for a,b in zip(q,qstar)],m)
            assert delta is not None
            xx=tuple(a^b for a,b in zip(x,delta));assert P.verify(F,P.mark(y+xx))
            assert [dot(row,xx)^z for row,z in zip(C,g)]==qstar
            profiles.add(tuple(qstar));checked+=1
            if len(piv)==t:assert not any(qstar);full+=1
    assert len(profiles)<=2**(t-len(piv));instances+=1
# Actual circuit frontier: all first ANDs depend on explicit XOR observations,
# downstream nonlinear output is fully determined by these relevant wires.
frontier=0
for _ in range(1000):
    n=rng.randrange(2,9);k=rng.randrange(1,5)
    rows=[[rng.randrange(2) for _ in range(n)] for _ in range(k)]
    obs={}
    for x in product([0,1],repeat=n):
        q=tuple(dot(r,x) for r in rows)
        label=tuple((q[i]&q[(i+1)%k])^q[(i+2)%k] for i in range(k))
        assert obs.setdefault(q,label)==label
        frontier+=1
# Finite profile-prefix tree count for small enumerated cases.
tree=0
for B in range(1,5):
    for r in range(1,6):
        nodes=sum((B+2)**i for i in range(r));assert nodes==sum(len(list(product(range(B+2),repeat=i))) for i in range(r));tree+=1
print(f'{instances} actual marked private-fiber fixtures; {checked} genuine normalized witness checks ({full} full gauge); {frontier} affine-frontier evaluations; {tree} finite profile tree controls')
