"""Actual raw one-sided sandwich family F=A_i AND (A_j OR G).
Code consumes atom mask, not positive witnesses; G arbitrary legal
marked CNF, exact decoder/transport tested with pinned native verifier."""
from pathlib import Path
from itertools import product
import importlib.util, sys, json
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)

def mark(w):return tuple(w)+(1,)
def unmark(w):return tuple(w[:-1]) if w and w[-1]==1 else None
def enc(cs):return mark(N.encode_formula(cs))
def verify(F,w):
    r=unmark(F);a=unmark(w)
    return r is not None and a is not None and N.raw_verify(r,a)
def parse(F):
    r=unmark(F)
    if r is None or len(r)%3:return None
    t=[4*r[i]+2*r[i+1]+r[i+2] for i in range(0,len(r),3)]
    i=0;out=[]
    while i<len(t):
        if t[i]!=0:return None
        i+=1;c=[]
        while i<len(t) and t[i]!=1:
            if t[i] not in (2,3):return None
            s=int(t[i]==2);i+=1;k=i
            while i<len(t) and t[i]==4:i+=1
            if i==k or i>=len(t) or t[i]!=5:return None
            c.append((i-k-1,s));i+=1
        if i==len(t):return None
        i+=1;out.append(tuple(c))
    return tuple(out)
def width(cs):return 1+max((j for c in cs for j,_ in c),default=-1)
TAG0=((0,1),(0,0));TAG1=((0,0),(0,1));DELIM=((0,1),(0,0),(0,1))
MAGIC=(1,0,0,1)
def tag(b):return TAG1 if b else TAG0
def ubits(n,k):return tuple((n>>j)&1 for j in reversed(range(k)))
def val(bs):
    a=0
    for b in bs:a=2*a+b
    return a
def make(X,i,j,G):
    assert 0<=i<len(X) and 0<=j<len(X)
    ai,aj,g=parse(X[i]),parse(X[j]),parse(G)
    assert ai is not None and aj is not None and g is not None
    k=max(1,(len(X)-1).bit_length())
    prefix=tuple(tag(b) for b in (*MAGIC,*ubits(i,k),*ubits(j,k)))
    # Exact raw query includes G's marked bits in tautological metadata.
    cs=list(prefix)+[DELIM]+[tag(b) for b in G]+[DELIM]
    # Dummy x0, branch x1; three disjoint base/witness blocks.
    oi=2;ni=width(ai);oj=oi+ni;nj=width(aj);og=oj+nj;ng=width(g)
    for c in ai:cs.append(tuple((oi+x,s) for x,s in c))
    for c in aj:cs.append(((1,0),)+tuple((oj+x,s) for x,s in c))
    for c in g:cs.append(((1,1),)+tuple((og+x,s) for x,s in c))
    total=og+ng;cs.append(((total-1,1),(total-1,0)))
    F=enc(tuple(cs));L=(oi,ni,oj,nj,og,ng,total)
    assert parse(F)==tuple(cs) and width(parse(F))==total
    return F,L,N.encode_formula(prefix)
def decode(X,F):
    cs=parse(F)
    if cs is None:return None
    k=max(1,(len(X)-1).bit_length());n=len(MAGIC)+2*k
    if len(cs)<=n or cs[n]!=DELIM:return None
    hdr=cs[:n]
    if any(c not in (TAG0,TAG1) for c in hdr):return None
    bs=tuple(int(c==TAG1) for c in hdr)
    if bs[:len(MAGIC)]!=MAGIC:return None
    i=val(bs[len(MAGIC):len(MAGIC)+k]);j=val(bs[-k:])
    if i>=len(X) or j>=len(X):return None
    g=[];h=n+1
    while h<len(cs) and cs[h]!=DELIM:
        if cs[h] not in (TAG0,TAG1):return None
        g.append(int(cs[h]==TAG1));h+=1
    if h==len(cs) or parse(tuple(g)) is None:return None
    rebuilt,L,prefix=make(X,i,j,tuple(g))
    return (i,j,tuple(g),L,prefix) if rebuilt==F else None

def lift(X,F,wi,wj):
    data=decode(X,F)
    if data is None:return None
    i,j,g,L,_=data;oi,ni,oj,nj,og,ng,total=L
    if not verify(X[i],wi) or not verify(X[j],wj):return None
    a=[0]*total;a[1]=1
    a[oi:oi+ni]=unmark(wi);a[oj:oj+nj]=unmark(wj)
    return mark(a)
def project(X,F,w):
    data=decode(X,F)
    if data is None or not verify(F,w):return None
    i,j,g,L,_=data;oi,ni,oj,nj,og,ng,total=L
    a=unmark(w);wi=mark(a[oi:oi+ni])
    assert verify(X[i],wi)
    # Full branch witness can be reconstructed too, but only mandatory
    # projection to i is needed for lower necessary condition.
    if a[1]:assert verify(X[j],mark(a[oj:oj+nj]))
    else:assert verify(g,mark(a[og:og+ng]))
    return i,wi

def decide(mask,i,j):
    if not mask[i]:return False
    if mask[j]:return True
    return None # actual unresolved interval
def allw(F):
    n=width(parse(F))
    return [mark(a) for a in product(range(2),repeat=n) if verify(F,mark(a))]
# Actual old atoms: genuinely negative empty clause, two distinct genuine positives.
X=(enc(((),)),enc((((0,1),),)),enc((((0,0),),((0,0),(0,1)))))
mask=tuple(bool(allw(x)) for x in X)
assert mask==(False,True,True)
# Dynamic raw leaf G varies arbitrarily across these legal examples,
# including both positive and negative formula bodies.
Gs=[enc(()),enc(((),)),enc((((0,1),),)),enc((((0,0),),)),enc((((1,1),),)),enc((((0,1),),((0,0),)))]
checks=gap=neg=pos=proj=0
prefix_items={}
for i,j in product(range(len(X)),repeat=2):
    verdict=decide(mask,i,j)
    for G in Gs:
        F,L,prefix=make(X,i,j,G)
        assert decode(X,F)==(i,j,G,L,prefix)
        ws=allw(F);actual=bool(ws)
        if verdict is None:gap+=1
        elif verdict:
            assert actual
            w=lift(X,F,allw(X[i])[0],allw(X[j])[0]);assert w is not None and verify(F,w)
            pos+=1
        else:
            assert not actual;neg+=1
        for w in ws:
            assert project(X,F,w)[0]==i;proj+=1
        checks+=1
        if verdict is not None:
            prefix_items[prefix]=verdict
# The same gap pair (positive i, negative j) can be satisfiable or not
# depending on arbitrary G, so a mask-only verdict on gap is unsound.
assert decide(mask,1,0) is None
assert bool(allw(make(X,1,0,Gs[0])[0]))
assert not bool(allw(make(X,1,0,Gs[1])[0]))
F=make(X,1,2,Gs[0])[0]
assert decode(X,enc(parse(F)+(TAG0,))) is None

# Actual original physical table for covered canonical header prefixes.
# The transition table is produced solely from atom-mask interval
# decisions; no actual positive witness word is stored in this code.
trie=[{}];end={}
for prefix,ans in prefix_items.items():
    s=0
    for b in prefix:
        if b not in trie[s]:trie[s][b]=len(trie);trie.append({})
        s=trie[s][b]
    end[s]=ans
q=len(trie)
def row(s,a,w):
    if s in end:return N.Row(q if end[s] else q+1,(0,)*5+(1,)+(1,)*5)
    if a==0:return N.Row(0,(0,)*5+(2,)+(1,)*5)
    if a==3 or a-1 not in trie[s]:return N.Row(q+1,(0,)*5+(1,)+(1,)*5)
    return N.Row(trie[s][a-1],(0,)*5+(2,)+(1,)*5)
rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
assert len(rows)==q*972 and all(t.dest<=q+1 and len(t.actions)==11 and max(t.actions)<3 for t in rows)
def actual(s,a,w):return rows[N.scan_index(s,a,w)]
runs=0
for i,j in product(range(len(X)),repeat=2):
    verdict=decide(mask,i,j)
    if verdict is None:continue
    for G in Gs:
        F,L,prefix=make(X,i,j,G);raw=unmark(F)
        M=N.Machine(raw,5,q,actual);M.run(len(raw)+2)
        assert M.s==(q if verdict else q+1) and 0<M.t<=len(raw)+2
        # Physical code did not see external selected assignment; attach
        # separate genuine YES witness only after real native run.
        if verdict:
            w=lift(X,F,allw(X[i])[0],allw(X[j])[0]);assert verify(F,w)
        runs+=1
print(f"{checks} exact decoder/sandwich tests, {pos} external YES lifts, {neg} safe NO, {gap} explicit gaps, {proj} genuine lower projections")
print(f"witnessless native covered-family table q={q}, rows={len(rows)}, {runs} actual first-terminals; gap pair satisfiable/unsatisfiable as G changes")

# Combinatorial finite-lattice/prime mask separation controls. A truth
# mask is a prime ideal of free distributive lattice of atom expressions.
# Actual relative lattice must additionally impose ALL semantic reductions,
# not merely an arbitrary finite list of certified relations.
vals=list(product((0,1),repeat=3)) # protected atom0, atoms1,2
# monotone endpoints L=x1,U=x1 AND x2. Test optional fixed atom constraints.
def L(v):return v[1]
def U(v):return v[1] and v[2]
cases=0
for fixed in product((-1,0,1),repeat=3):
    base=[v for v in vals if all(a==-1 or v[j]==a for j,a in enumerate(fixed))]
    good=[v for v in base if not v[0]]
    quotient=[v for v in good if L(v)==U(v)]
    # Finite maximal addability over this actual finite valuation domain.
    for v in good:
        P={j for j,x in enumerate(v) if x}
        if any(all(w[j] for j in P) and sum(w)>sum(v) for w in good):continue
        for j,x in enumerate(v):
            if not x:
                assert all(w[0] or not w[j] or any(not w[k] for k in P) for w in base)
    assert bool(quotient)==any(not v[0] and L(v)==U(v) for v in base)
    cases+=1
assert any(not v[0] and L(v)==U(v) for v in vals)
# If x1 forced positive and x2 forced negative, no sandwich-compatible
# mask, even when the underlying protected atom is safely omitted.
assert not any(not v[0] and v[1] and not v[2] and L(v)==U(v) for v in vals)
print(f"{cases} finite mask/quotient and maximal conditional guard controls")
