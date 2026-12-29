from pathlib import Path
from itertools import product
from random import Random
import importlib.util,sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("g1820raw",p)
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=Random(1820)
def dot(a,b):return sum(x*y for x,y in zip(a,b))%2
def rref(rows,n):
    M=[list(row) for row in rows]; piv=[];r=0
    for j in range(n):
        i=next((i for i in range(r,len(M)) if M[i][j]),None)
        if i is None:continue
        M[r],M[i]=M[i],M[r]
        for i in range(len(M)):
            if i!=r and M[i][j]:M[i]=[a^b for a,b in zip(M[i],M[r])]
        piv.append(j);r+=1
    return M,piv
def residual(A,B,c,m,s):
    M,piv=rref([a+b+[d] for a,b,d in zip(A,B,c)],m)
    rows=[row[m:] for row in M if not any(row[:m])]
    R,_=rref(rows,s+1)
    return sorted(tuple(row) for row in R if any(row))
def solve(A,B,c,y,m):
    R,piv=rref([a+[dot(b,y)^d] for a,b,d in zip(A,B,c)],m)
    if any(not any(row[:-1]) and row[-1] for row in R):return None
    x=[0]*m
    for i,j in enumerate(piv):x[j]=R[i][-1]
    return tuple(x)
def row_clauses(ids,rhs):
    return [tuple((v,1-z) for v,z in zip(ids,b)) for b in product([0,1],repeat=len(ids)) if sum(b)%2!=rhs]
def hclauses(s):
    return [((0,1),(1,1)),((1,0),(s-1,1))]
def compile_f(A,B,c,m,s):
    C=hclauses(s)+[((v,0),(v,1)) for v in range(s+m)]
    for a,b,d in zip(A,B,c):
        ids=[i for i,z in enumerate(b) if z]+[s+i for i,z in enumerate(a) if z]
        C.extend(row_clauses(ids,d))
    return P.encode(tuple(C))
def compile_g(rows,s):
    C=hclauses(s)+[((v,0),(v,1)) for v in range(s)]
    for row in rows:C.extend(row_clauses([i for i,v in enumerate(row[:-1]) if v],row[-1]))
    return P.encode(tuple(C))
tests=pr=lf=0
for _ in range(500):
    m=rng.randint(1,4);s=rng.randint(2,3);r=rng.randint(1,5)
    A=[[rng.randrange(2) for _ in range(m)] for _ in range(r)]
    B=[[rng.randrange(2) for _ in range(s)] for _ in range(r)]
    c=[rng.randrange(2) for _ in range(r)]
    rows=residual(A,B,c,m,s);F=compile_f(A,B,c,m,s);G=compile_g(rows,s)
    for y in product([0,1],repeat=s):
        good=P.verify(G,P.mark(y))
        x=solve(A,B,c,y,m)
        if good:
            assert x is not None and P.verify(F,P.mark(y+x))
            lf+=1
        witnessed=False
        for x0 in product([0,1],repeat=m):
            if P.verify(F,P.mark(y+x0)):
                assert good
                pr+=1;witnessed=True
        assert good==witnessed
    tests+=1
# Full authentic key bytes encoded as genuine private unit constraints; core H unchanged.
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def msg(G):return len(G).to_bytes(8,'big')+bytes(G)
positive=P.encode((((0,1),(1,1)),))
negative=P.encode((((0,1),),((0,0),)))
sig=sk.sign(msg(negative))
raws=set();sigs=lifts=0
for _ in range(12):
    another=Ed25519PrivateKey.generate().public_key().public_bytes_raw()
    k=pk.public_bytes_raw()+another
    bits=tuple((v>>i)&1 for v in k for i in reversed(range(8)))
    # A=I: actual literal x_i=k_i. Core expected is H; actual compiler exact.
    for G,posit in [(positive,True),(negative,False)]:
        C=P.parse(G);s=P.width(C)
        F=P.encode(C+tuple(((s+i,v),) for i,v in enumerate(bits)))
        assert P.parse(F)==C+tuple(((s+i,v),) for i,v in enumerate(bits))
        raws.add(F)
        if posit:
            w=(1,0)+bits
            assert P.verify(F,P.mark(w)) and P.verify(G,P.mark(w[:s]))
            lifts+=1
        else:
            pk.verify(sig,msg(G));sigs+=1
assert len(raws)==24
print(f"{tests} actual private-linear/nonlinear-residual CNFs, {pr} genuine projections, {lf} genuine Gaussian lifts; {len(raws)} distinct full-key-dependent raw formulas, {sigs} same-core signature checks, {lifts} exact positive raw lifts")
# Two-round affine gauge of semantic label with actual signatures, final-q raw
# private equations include authentic key bytes and previous signature bytes.
# Virtual target row fixed before generation of final keys.
target=(0,1)
Gtable=[negative,positive]
for trial in range(8):
    signers=[Ed25519PrivateKey.generate(), Ed25519PrivateKey.generate()]
    keys=[s.public_key().public_bytes_raw() for s in signers]
    k=keys[0]+keys[1]
    observed=(k[0]&1,k[32]&1)
    h=tuple(x^z for x,z in zip(observed,target))
    previous=b""
    for i in range(2):
        bit=observed[i]^h[i]; assert bit==target[i]
        G=Gtable[bit]; C=P.parse(G);s=P.width(C)
        payload=k+bytes(h)+previous
        private=tuple((v>>j)&1 for v in payload for j in reversed(range(8)))
        F=P.encode(C+tuple(((s+j,z),) for j,z in enumerate(private)))
        assert P.parse(F)==C+tuple(((s+j,z),) for j,z in enumerate(private))
        if bit==0:
            sig0=signers[i].sign(msg(G))
            signers[i].public_key().verify(sig0,msg(G))
            previous=sig0  # actual q-dependent previous signed-response field
        else:
            assert P.verify(F,P.mark((1,0)+private))
print("8 two-round final-list gauge fixtures, 16 actual core responses with q/private-record-dependent raw keys")
