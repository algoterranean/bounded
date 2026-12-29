"""Early signed affine-consequence extraction using actual raw Val and Q."""
from pathlib import Path
from itertools import product
import random,sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def mark(x):return bytes(Q.mark(x))
def dot(a,b):return (a&b).bit_count()%2
def solve(rows,n):
    """Rows (coefficient mask,rhs); affine particular/basis, no enumeration."""
    r=[a|(b<<n) for a,b in rows];piv=[];k=0
    for j in range(n):
        h=next((i for i in range(k,len(r)) if r[i]>>j&1),None)
        if h is None:continue
        r[k],r[h]=r[h],r[k]
        for i in range(len(r)):
            if i!=k and r[i]>>j&1:r[i]^=r[k]
        piv.append(j);k+=1
    if any(x==(1<<n) for x in r):return None
    a=sum(((r[i]>>n)&1)<<j for i,j in enumerate(piv))
    B=[]
    for h in range(n):
        if h in piv:continue
        B.append((1<<h)|sum(((r[i]>>h)&1)<<j for i,j in enumerate(piv)))
    return a,B
def pmul(A,B):
    C=set()
    for a in A:
        for b in B:
            x=a|b
            if x in C:C.remove(x)
            else:C.add(x)
    return C
def lift(a,B,t):
    for i,b in enumerate(B):
        if t>>i&1:a^=b
    return a
def bits(a,m):return tuple((a>>i)&1 for i in range(m))
def params(a,B,cap=None):
    cnt=1<<len(B)
    return [lift(a,B,j) for j in range(cnt if cap is None else min(cnt,cap))]
def project(C,a,B,m):
    n=len(B)
    W=[]
    for j in range(m):
        W.append(({0} if (a>>j)&1 else set())|{1<<i for i,b in enumerate(B) if (b>>j)&1})
    cols={}
    for k,cl in enumerate(C):
        P={0}
        for j,b in cl:P=pmul(P,W[j]^({0} if b else set()))
        for p in P:cols[p]=cols.get(p,0)^(1<<k)
    high=[x for p,x in cols.items() if p.bit_count()>=2]
    H0,H=solve([(x,0) for x in high],len(C))
    assert H0==0
    eqs=[(sum(dot(h,cols.get(1<<i,0))<<i for i in range(n)),dot(h,cols.get(0,0))) for h in H]
    sol=solve(eqs,n)
    return cols,H,sol
rng=random.Random(2325)
cases=pair=0
for m in (3,4,5,6):
  for _ in range(30):
    C=[tuple((j,rng.randrange(2)) for j in rng.sample(range(m),rng.randrange(1,4)))
       for _ in range(9)]
    C.append(((m-1,0),(m-1,1)))
    F=mark(N.encode_formula(C))
    # genuinely independent transformed basis, each includes a designated pivot
    d=rng.randrange(1,m+1);B=[(1<<i)|sum(rng.randrange(2)<<j for j in range(d,m)) for i in range(d)]
    a=rng.randrange(1<<m)
    cols,H,sol=project(C,a,B,m)
    sols=set(params(*sol)) if sol else set()
    for t in range(1<<d):
        w=bits(lift(a,B,t),m)
        e=sum(int(not any(w[j]==b for j,b in cl))<<i for i,cl in enumerate(C))
        p=0
        for mon,v in cols.items():
            if mon&t==mon:p^=v
        assert e==p
        real=bool(Q.val(F,mark(w)));assert real==(e==0)
        assert (t in sols)==all(dot(h,e)==0 for h in H)
        if real:assert t in sols
        pair+=1
    cases+=1
print('actual raw affine envelopes',cases,'crossed parameter Val/linear consequence checks',pair)

def packet(E,ep,u,F,w):
    M=N.Machine(Q.unmark(F),5,ep[0],lambda s,a,ws:ep[1][N.scan_index(s,a,ws)])
    hist=[P.snap(M)]
    while M.s<ep[0]:M.step();hist.append(P.snap(M))
    return bytes(Q.packet(P.build(E,Q.unmark(F),hist,len(Q.unmark(u)),w)))
clock=mark((1,))
codes=[]
for terminal in (1,2):
    E=N.serialize([N.Row(terminal,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
    codes.append((E,N.parse(E,5)))
qbits=0
for k in (1,2,3,4):
    m=2*k;C=[]
    # Two nonunit clauses per x_i, with actual y_i combinations.
    # Their XOR failure syndrome forces x_i=0. Nonlinear terms cancel.
    for i in range(k):
        C.extend([((i,0),(k+i,0)),((i,0),(k+i,1))])
    F=mark(N.encode_formula(C))
    first=(1,)*k+(0,)*k
    assert not Q.val(F,mark(first))
    E0,ep0=codes[1];z0=packet(E0,ep0,clock,F,None)
    assert Q.qcheck(E0,clock,F,mark(first),z0,ep0)
    # Late source genuinely reads full earlier physical record; deterministic
    # y bits vary with a hash of that record. Same raw key exactly.
    h=0
    for b in z0:h=((h*3)^b)&((1<<k)-1)
    late=(0,)*k+bits(h,k)
    assert Q.val(F,mark(late))
    assert not Q.qcheck(E0,clock,F,mark(late),z0,ep0)
    # Early extraction uses only F and identity envelope, never z0.
    _,H,sol=project(C,0,[1<<i for i in range(m)],m)
    assert sol is not None and len(sol[1])==k
    assert all(Q.val(F,mark(bits(t,m))) for t in params(*sol))
    chosen=bits(params(*sol,cap=1)[0],m)
    E1,ep1=codes[0];z1=packet(E1,ep1,clock,F,chosen)
    assert Q.qcheck(E1,clock,F,mark(first),z1,ep1)
    # Actual same-raw repeat, recomputed source observes genuine changed record.
    hh=0
    for b in z1:hh=((hh*3)^b)&((1<<k)-1)
    assert Q.qcheck(E1,clock,F,mark((0,)*k+bits(hh,k)),z1,ep1)
    qbits+=len(z0)+len(z1)
print('actual immutable NO-upgrade and early YES replacement fixtures',4,'full Q packets',8,'bits',qbits)
# No affine consequence despite one unique witness: raw clauses exclude
# each nonzero vector of F2^d. Canonical clause width ≤3 for d=2,3.
for d in (2,3):
    C=[tuple((j,1-((x>>j)&1)) for j in range(d)) for x in range(1,1<<d)]
    F=mark(N.encode_formula(C))
    _,H,sol=project(C,0,[1<<i for i in range(d)],d)
    sols=params(*sol)
    assert sols==[0] # full span has affine singleton, not an obstruction
# A genuine nonlinear graph (w0 xor w1*w2=0) has full affine hull,
# so affine consequences impose no restrictions in its three variables.
C=[tuple((j,1-((x>>j)&1)) for j in range(3)) for x in range(8)
   if ((x&1)!=(((x>>1)&1)*((x>>2)&1)))]
F=mark(N.encode_formula(C))
_,H,sol=project(C,0,[1,2,4],3)
assert len(params(*sol))==8
assert sum(bool(Q.val(F,mark(bits(x,3)))) for x in params(*sol))==4
print('actual 3CNF nonlinear graph affine-spurious candidates',4)
def closure(C,a,B,m):
    dims=[len(B)]
    while True:
        _,H,sol=project(C,a,B,m)
        if sol is None:return None,dims
        t0,T=sol
        if len(T)==len(B):return (a,B),dims
        a,B=lift(a,B,t0),[lift(0,B,t) for t in T]
        dims.append(len(B))
# Genuine no-unit 2CNF chain: first pair forces x0=0; next clause
# x0∨x2 and its successors yield new affine constraints AFTER restriction.
for k in (1,2,3,4,5):
    m=k+2
    C=[((0,0),(1,0)),((0,0),(1,1)),((0,1),(2,1))]
    for i in range(2,m-1):C.append(((i,0),(i+1,1)))
    F=mark(N.encode_formula(C))
    result,dims=closure(C,0,[1<<i for i in range(m)],m)
    assert dims==list(range(m,0,-1)) and result is not None
    assert all(Q.val(F,mark(bits(w,m))) for w in params(*result))
# Fixed-point obstruction with disjoint 3-bit nonlinear graphs.
for k in (1,2,3):
    d=3*k;C=[]
    for i in range(k):
        C.extend(tuple((3*i+j,1-((x>>j)&1)) for j in range(3)) for x in range(8)
            if (x&1)!=(((x>>1)&1)*((x>>2)&1)))
    F=mark(N.encode_formula(C))
    result,dims=closure(C,0,[1<<i for i in range(d)],d)
    assert dims==[d] and result is not None
    assert sum(bool(Q.val(F,mark(bits(w,d)))) for w in params(*result))==4**k
print('iterated affine closure chain cases',5,'nonlinear fixed-point exponential block cases',3)
