"""Actual PaperII raw CNF affine witness-support query constructor.
No external SAT oracle. Independent pinned native_wrapper raw verifier and
original native decision row semantics are used for finite controls."""
from itertools import product
from pathlib import Path
import importlib.util, sys, random
from dataclasses import dataclass
HERE=Path(__file__).resolve().parent
native_path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",native_path)
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)

def mark(w):return tuple(w)+(1,)
def unmark(w):return tuple(w[:-1]) if w and w[-1]==1 else None
def encode(cnf):return mark(N.encode_formula(cnf))
def verify(F,w):
    raw=unmark(F);a=unmark(w)
    return raw is not None and a is not None and N.raw_verify(raw,a)

def parse(F):
    raw=unmark(F)
    if raw is None or len(raw)%3:return None
    ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    i=0;out=[]
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;c=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return None
            s=ts[i]==2;i+=1;start=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==start or i>=len(ts) or ts[i]!=5:return None
            c.append((i-start-1,int(s)));i+=1
        if i==len(ts):return None
        i+=1;out.append(tuple(c))
    return tuple(out)

def width(cnf):return 1+max((j for c in cnf for j,_ in c),default=-1)
# Distinct tautological order tags; reserved dummy var x0.
TAG0=((0,1),(0,0));TAG1=((0,0),(0,1))
DELIM=((0,1),(0,0),(0,1))
MAGIC=(1,0,1,1)
def tag(a):return TAG1 if a else TAG0

def header(A,b,m):
    assert len(A)==len(b) and all(len(row)==m for row in A)
    bits=(*MAGIC,*([1]*len(A)),0,*(x for row,z in zip(A,b) for x in (*row,z)))
    return tuple(tag(x) for x in bits)+(DELIM,)

@dataclass
class Layout:
    m:int
    select:list
    bases:list
    gates:list
    width:int

def make(X,A,b):
    m=len(X);A=tuple(tuple(r) for r in A);b=tuple(b)
    if len(A)!=len(b) or any(len(r)!=m or any(x not in (0,1) for x in r) for r in A) or any(x not in (0,1) for x in b):
        raise ValueError("invalid binary affine parameters")
    fs=[parse(F) for F in X]
    if any(f is None for f in fs):raise ValueError("invalid base word")
    body=list(header(A,b,m));sel=list(range(1,m+1));off=m+1;bases=[];gates=[]
    for j,f in enumerate(fs):
        n=width(f);bases.append((off,n))
        for c in f:body.append(((sel[j],0),)+tuple((off+k,s) for k,s in c))
        off+=n
    for row,rhs in zip(A,b):
        support=[sel[j] for j,x in enumerate(row) if x]
        if not support:
            if rhs:body.append(())
            continue
        cur=support[0]
        for j in support[1:]:
            g=off;off+=1;gates.append((cur,j,g))
            body.extend([((cur,0),(j,0),(g,0)),((cur,1),(j,1),(g,0)),
                         ((cur,1),(j,0),(g,1)),((cur,0),(j,1),(g,1))])
            cur=g
        body.append(((cur,rhs),))
    # Ensure all allocated witness slots included in formulaWidth, including
    # holes and inactive copied words. This tautology never affects truth.
    body.append(((off-1,1),(off-1,0)))
    F=encode(tuple(body));L=Layout(m,sel,bases,gates,off)
    assert width(parse(F))==off and parse(F)==tuple(body)
    return F,L

def decode(X,F):
    cs=parse(F)
    if cs is None:return None
    bits=[];i=0
    while i<len(cs) and cs[i]!=DELIM:
        if cs[i]==TAG0:bits.append(0)
        elif cs[i]==TAG1:bits.append(1)
        else:return None
        i+=1
    if i==len(cs) or tuple(bits[:len(MAGIC)])!=MAGIC:return None
    h=bits[len(MAGIC):]
    if 0 not in h:return None
    r=h.index(0);p=h[r+1:];m=len(X)
    if len(p)!=r*(m+1):return None
    A=tuple(tuple(p[j*(m+1):j*(m+1)+m]) for j in range(r))
    b=tuple(p[j*(m+1)+m] for j in range(r))
    rebuilt,L=make(X,A,b)
    return (A,b,L) if rebuilt==tuple(F) else None

def matvec(A,z):return tuple(sum(x*y for x,y in zip(r,z))%2 for r in A)

def solve_cert(A,b,B):
    """Exact Gaussian elimination on allowed support coordinates.
    A negative returns dual y with y*A_B=0, y*b=1."""
    m=len(B);cols=[j for j in range(m) if B[j]]
    rcount=len(A)
    rows=[[row[j] for j in cols]+[rhs] for row,rhs in zip(A,b)]
    y=[[int(i==j) for j in range(rcount)] for i in range(rcount)]
    piv=[];r=0
    for j in range(len(cols)):
        h=next((k for k in range(r,len(rows)) if rows[k][j]),None)
        if h is None:continue
        rows[r],rows[h]=rows[h],rows[r];y[r],y[h]=y[h],y[r]
        for k in range(len(rows)):
            if k!=r and rows[k][j]:
                rows[k]=[x^v for x,v in zip(rows[k],rows[r])]
                y[k]=[x^v for x,v in zip(y[k],y[r])]
        piv.append(j);r+=1
    bad=next((i for i,row in enumerate(rows) if not any(row[:-1]) and row[-1]),None)
    if bad is not None:
        d=tuple(y[bad])
        assert sum(x*v for x,v in zip(d,b))%2==1
        assert all(sum(d[i]*A[i][j] for i in range(rcount))%2==0 for j in cols)
        return None,d
    z=[0]*m
    for k,j in enumerate(piv):z[cols[j]]=rows[k][-1]
    assert matvec(A,z)==tuple(b) and all(not x or B[j] for j,x in enumerate(z))
    return tuple(z),None

def solve(A,b,B):return solve_cert(A,b,B)[0]

def dot_col(A,y,j):return sum(y[i]*A[i][j] for i in range(len(A)))%2

def rank(A,B):
    # count independent rows restricted to selected columns
    cols=[j for j,x in enumerate(B) if x]
    rs=[[r[j] for j in cols] for r in A];h=0
    for j in range(len(cols)):
        k=next((k for k in range(h,len(rs)) if rs[k][j]),None)
        if k is None:continue
        rs[h],rs[k]=rs[k],rs[h]
        for k in range(h+1,len(rs)):
            if rs[k][j]:rs[k]=[x^y for x,y in zip(rs[k],rs[h])]
        h+=1
    return h

def lift(X,A,b,L,z,bank):
    if matvec(A,z)!=tuple(b):return None
    a=[0]*L.width
    for j,x in enumerate(z):
        a[L.select[j]]=x;off,n=L.bases[j]
        if x:
            if j not in bank or not verify(X[j],bank[j]):return None
            w=unmark(bank[j]);assert len(w)==n
            a[off:off+n]=w
    for x,y,g in L.gates:a[g]=a[x]^a[y]
    return mark(a)

def project(X,F,w):
    data=decode(X,F)
    if data is None or not verify(F,w):return None
    A,b,L=data;a=unmark(w);z=tuple(a[j] for j in L.select)
    assert matvec(A,z)==tuple(b)
    out={}
    for j,x in enumerate(z):
        if x:
            off,n=L.bases[j];v=mark(a[off:off+n]);assert verify(X[j],v)
            out[j]=v
    return z,out

# A finite actual native code that recognizes selected canonical metadata
# prefixes. It is only tested on the decoded finite fixture, never claimed
# to recognize all raw inputs correctly.
def prefix_code(items):
    trie=[{}];terminal={}
    for prefix,ans in items:
        s=0
        for b in prefix:
            if b not in trie[s]:
                trie[s][b]=len(trie);trie.append({})
            s=trie[s][b]
        assert s not in terminal;terminal[s]=ans
    q=len(trie)
    def row(s,a,w):
        if s in terminal:return N.Row(q if terminal[s] else q+1,(0,)*5+(1,)+(1,)*5)
        if a==0:return N.Row(0,(0,)*5+(2,)+(1,)*5)
        if a==3 or a-1 not in trie[s]:return N.Row(q+1,(0,)*5+(1,)+(1,)*5)
        return N.Row(trie[s][a-1],(0,)*5+(2,)+(1,)*5)
    return q,row

# Base positive actual formulas with distinct syntax and known witnesses.
X=(encode((((0,1),),)),encode((((0,0),),((0,1),(0,0)))),
   encode((((1,1),),)))
W=(mark((1,)),mark((0,)),mark((0,1)))
assert all(verify(f,w) for f,w in zip(X,W))
rng=random.Random(1502)
linear=projected=lifted=negative=0
for m in range(1,4):
    base=X[:m];allbank={j:W[j] for j in range(m)}
    for _ in range(100):
        r=rng.randrange(4);A=tuple(tuple(rng.randrange(2) for j in range(m)) for i in range(r));b=tuple(rng.randrange(2) for _ in range(r))
        F,L=make(base,A,b)
        assert decode(base,F)==(A,b,L)
        for B in product(range(2),repeat=m):
            z,dual=solve_cert(A,b,B)
            feasible=[v for v in product(range(2),repeat=m) if matvec(A,v)==b and all(not v[j] or B[j] for j in range(m))]
            assert (z is not None)==bool(feasible);linear+=1
            if z is not None:
                w=lift(base,A,b,L,z,{j:W[j] for j in range(m) if B[j]})
                assert w is not None and verify(F,w) and project(base,F,w)[0]==z
                lifted+=1
            for v in product(range(2),repeat=m):
                if matvec(A,v)!=b:continue
                w=lift(base,A,b,L,v,allbank);assert w is not None
                vr,bank=project(base,F,w);assert vr==v
                projected+=1
                if z is None:
                    assert any(not B[j] and dot_col(A,dual,j) for j in bank)
                    # The actual projected witness supplies an omitted column
                    # outside the present span, so one such reveal increases rank.
                    j=next(j for j in bank if not B[j] and dot_col(A,dual,j))
                    B2=tuple(int(x or k==j) for k,x in enumerate(B))
                    assert rank(A,B2)==rank(A,B)+1
                    negative+=1
# Uniform adaptive rank-basis process protects anchor 0. It only
# consults the public matrix and current mask, requests a witness for
# an unselected nonanchor column iff it raises the current span.
basis_controls=0;reveals=0
for _ in range(200):
    m=3;r=rng.randrange(1,5)
    A=tuple(tuple(rng.randrange(2) for j in range(m)) for i in range(r))
    B=[0]*m
    bank={}
    for j in range(1,m):
        col=tuple(row[j] for row in A)
        z,dual=solve_cert(A,col,B)
        if z is None:
            assert dot_col(A,dual,j)==1
            rank0=rank(A,B);B[j]=1;bank[j]=W[j];reveals+=1
            assert rank(A,B)==rank0+1
    assert sum(B)==rank(A,B)<=r and not B[0]
    for b in product(range(2),repeat=r):
        assert (solve(A,b,B) is not None)==(solve(A,b,(0,1,1)) is not None)
        if solve(A,b,B) is not None:
            F,L=make(X,A,b);w=lift(X,A,b,L,solve(A,b,B),bank)
            assert w is not None and verify(F,w)
        basis_controls+=1
print(f"{basis_controls} adaptive rank-basis target controls, {reveals} nonanchor revelations")
# Canonical decoder rejects mutation outside metadata prefix.
F,L=make(X[:2],((1,1),),(1,))
bad=encode(parse(F)+(((0,1),(0,0)),))
assert decode(X[:2],bad) is None
assert solve(((1,1),),(1,),(1,1)) is not None and matvec(((1,1),),(1,1))!=(1,)

# Fixed selected mask B=(1,0), rows=1, all eight affine matrix+rhs queries.
bank2=X[:2];B=(1,0);items=[];queries=[]
for a,c,b in product(range(2),repeat=3):
    A=((a,c),);rhs=(b,);F,L=make(bank2,A,rhs)
    prefix=N.encode_formula(header(A,rhs,2))
    assert tuple(F[:-1][:len(prefix)])==prefix
    ans=solve(A,rhs,B) is not None
    items.append((prefix,ans));queries.append((F,ans))
q,row=prefix_code(items)
# Exact original legal source row table; finite physical step tests use
# fixed row array, not host Gaussian elimination during native run.
rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
assert len(rows)==q*972 and all(r.dest<=q+1 and len(r.actions)==11 and max(r.actions)<3 for r in rows)
def actual(s,a,w):return rows[N.scan_index(s,a,w)]
for F,ans in queries:
    raw=unmark(F);M=N.Machine(raw,5,q,actual)
    assert M.run(len(raw)+2)==(q if ans else q+1)
    assert M.t<=len(raw)+2 and M.t>0
print(f"{linear} exact restricted affine solves; {lifted} actual marked witness lifts; {projected} actual projections; {negative} omitted-witness NO controls")
print(f"actual finite decoded-family native table q={q}, rows={len(rows)}, eight literal-degree-one prefix first-terminals passed; noncanonical input not covered")
