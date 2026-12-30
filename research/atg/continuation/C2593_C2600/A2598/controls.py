"""Explicit affine resampling oracle, actual native marked CNF and local subpack.
No unproved arbitrary-source decomposition; finite controls only."""
from pathlib import Path
from random import Random
from itertools import product
from fractions import Fraction
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N
rng=Random(2598)

def parity(x):return x.bit_count()&1
def read(A,x):return sum(parity(a&x)<<i for i,a in enumerate(A))

def solve(rows,bits,n):
    tab={}
    for a,b in zip(rows,bits):
        while a:
            j=a.bit_length()-1
            if j in tab:
                h,c=tab[j];a^=h;b^=c
            else:tab[j]=(a,b);break
        if not a and b:return None
    x=0
    for j,(a,b) in sorted(tab.items()):
        if parity(a&x)!=b:x^=1<<j
    return x

def rank(rows):
    tab={}
    for a in rows:
        while a:
            j=a.bit_length()-1
            if j in tab:a^=tab[j]
            else:tab[j]=a;break
    return len(tab)

def correction(As,adj,i,n):
    Ai=As[i]
    rest=[a for j,Aj in enumerate(As) if j!=i and j not in adj[i] for a in Aj]
    assert rank(Ai)==len(Ai)
    if rank(Ai+rest)!=len(Ai)+rank(rest):return None
    L=[]
    for k in range(len(Ai)):
        x=solve(Ai+rest,[int(j==k) for j in range(len(Ai))]+[0]*len(rest),n)
        assert x is not None and read(Ai,x)==1<<k and read(rest,x)==0
        L.append(x)
    return L

def lift(L,d):
    x=0
    for i,z in enumerate(L):
        if (d>>i)&1:x^=z
    return x

def graph_fixture(blocks):
    # Two bits per latent block, forbidden events on adjacent blocks.
    # Dense invertible change of coordinates obscures raw variable locality.
    n=2*blocks
    mix=[1<<i for i in range(n)]
    for _ in range(n*8):
        i,j=rng.sample(range(n),2);mix[i]^=mix[j]
    assert rank(mix)==n
    As=[mix[2*i:2*i+4] for i in range(blocks-1)]
    adj=[{j for j in range(len(As)) if abs(i-j)==1} for i in range(len(As))]
    bs=[rng.randrange(16) for _ in As]
    lifts=[correction(As,adj,i,n) for i in range(len(As))]
    assert all(L is not None for L in lifts)
    delta=max(map(len,adj),default=0)
    assert all(4*(delta+1)<=1<<len(A) for A in As)
    return n,As,adj,bs,lifts

def run(F,cap):
    n,As,Nbr,bs,L=F
    x=rng.randrange(1<<n);t=0
    while True:
        blocked=set();did=False
        for i,A in enumerate(As):
            if i not in blocked and read(A,x)==bs[i]:
                if t==cap:return None,t
                before=x
                x^=lift(L[i],rng.randrange(1<<len(A)))
                for j,Aj in enumerate(As):
                    if j!=i and j not in Nbr[i]:assert read(Aj,x)==read(Aj,before)
                blocked.add(i);blocked.update(Nbr[i]);t+=1;did=True
        if not did:return x,t

def native_formula(n,As,bs):
    # Write each distinct linear form as actual XOR gate chain, then forbid
    # the exact event values with an ordinary clause of opposite literals.
    gates=[];memo={};clauses=[[(n-1,True),(n-1,False)]]
    def form(a):
        if a in memo:return memo[a]
        js=[i for i in range(n) if a>>i&1]
        assert js
        u=js[0]
        for v in js[1:]:
            z=n+len(gates);gates.append((z,u,v))
            for x,y,w in product((0,1),repeat=3):
                if w!=x^y:clauses.append([(u,1-x),(v,1-y),(z,1-w)])
            u=z
        memo[a]=u;return u
    for A,b in zip(As,bs):
        clauses.append([(form(a),1-((b>>i)&1)) for i,a in enumerate(A)])
    f=bytes(Q.mark(N.encode_formula(clauses)))
    def witness(x):
        w=[(x>>i)&1 for i in range(n)]
        for z,u,v in gates:assert z==len(w);w.append(w[u]^w[v])
        return bytes(Q.mark(w))
    return f,witness,len(gates)

# Exact conditioned event × delta -> full space uniform bijection, not MC.
F=graph_fixture(4)
n,As,adj,bs,L=F;bij=pres=0
for i,A in enumerate(As):
    seen=set()
    for x in range(1<<n):
        if read(A,x)!=bs[i]:continue
        for d in range(1<<len(A)):
            y=x^lift(L[i],d);assert y not in seen;seen.add(y);bij+=1
            d0=read(A,y)^bs[i]
            assert d0==d and y^lift(L[i],d0)==x
            for j,Aj in enumerate(As):
                if j!=i and j not in adj[i]:
                    assert read(Aj,x)==read(Aj,y);pres+=1
    assert len(seen)==1<<n
# Pairwise independence alone is insufficient: e1, e2, e1+e2.
assert all(rank(a+b)==2 for a,b in [([1],[2]),([1],[3]),([2],[3])])
assert correction([[1],[2],[3]],[set(),set(),set()],0,2) is None

# Real native per-row sampler: choose occurrence then run the exact
# resampler for the explicit positive source, or fixed safe negative receipt.
rows=[];descriptors=[]
for blocks in [3,4,6,9]:
    G=graph_fixture(blocks);f,w,aux=native_formula(G[0],G[1],G[3])
    rows.append(f);descriptors.append((G,w,aux))
neg=bytes(Q.mark(N.encode_formula([[(0,True)],[(0,False)]])));rows.append(neg)
def safe_R(F,c):return F==neg and c==b'\x01'
native=fail=calls=0;hits=[0]*len(rows)
for rep in range(300):
    i=rng.randrange(len(rows))
    if i==len(descriptors):
        # Negative singleton residual is exactly raw F.
        assert safe_R(rows[i],b'\x01');hits[i]+=1;continue
    D,w,aux=descriptors[i]
    x,t=run(D,cap=2000);calls+=t
    if x is None:fail+=1;continue
    W=w(x);assert Q.val(rows[i],W);native+=1;hits[i]+=1
    # Corrupt at least one XOR gate output or force first forbidden latent row.
    if aux:
        b=bytearray(W);b[D[0]]^=1;assert not Q.val(rows[i],b)
    else:
        bad=solve(D[1][0],[(D[3][0]>>j)&1 for j in range(4)],D[0])
        assert not Q.val(rows[i],w(bad))
assert all(hits) and fail==0
# Original direct uniform acceptance may be exponentially sparse.
s=1500;density=Fraction(15,16)**s
assert density<Fraction(1,s**10)
print("exact uniform-bijection transitions",bij,"nonneighbor label preservations",pres)
print("pairwise-disjoint but jointly dependent obstruction PASS")
print("actual native local subpack attempts",300,"verified positives",native,"cutoff misses",fail,"resampling calls",calls,"all row hits",hits)
print("independent rank-4 units",s,"uniform density <",s**-10,"and affine-flat codimension >=",s)
