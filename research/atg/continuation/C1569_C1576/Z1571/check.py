from itertools import product
from random import Random
from pathlib import Path
import importlib.util,sys
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
rng=Random(1571)
def width(f):return 1+max((i for c in f for i,p in c),default=-1)
def val(f,w):return all(any(w[i]==p for i,p in c) for c in f)
def clean(G):
    n=width(G);F=[]
    for c in G:
        c=tuple(dict.fromkeys(c))
        if any((i,1-p) in c for i,p in c):continue
        F.append(c)
    while len(F)<2:
        F.append(((n,1),));n+=1
    return F,n
def compileH(G):
    F,n=clean(G);m=len(F)
    H=[];B=[]
    for j,c in enumerate(F):
        H.append(tuple(c)+tuple((n+i,1) for i in range(m) if i!=j))
        w=[0]*(n+m);w[n+j]=1
        for i,p in c:w[i]=1-p
        B.append(tuple(w))
    for j,c in enumerate(F):
        for i,p in c:
            H.append(((n+j,0),(i,1-p))+tuple((n+l,1) for l in range(m) if l!=j))
            w=[0]*(n+m);w[n+j]=1
            for a,b in c:w[a]=1-b
            w[i]=p
            B.append(tuple(w))
    for i in range(m):
        for j in range(i+1,m):
            H.append(((n+i,0),(n+j,0)))
            w=[0]*(n+m);w[n+i]=w[n+j]=1;B.append(tuple(w))
    return H,B,n,m,F

bankchecks=fullchecks=maskchecks=0
Fs=[(),((),),(((0,1),),),(((0,1),),((0,0),)),(((0,1),),((0,1),)),(((0,1),(0,0)),)]
for _ in range(70):
    n=rng.randrange(1,4);m=rng.randrange(0,5)
    Fs.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for j in range(m)))
for G in Fs:
    H,B,n,m,F=compileH(G)
    assert width(H)==n+m
    raw=N.encode_formula(H)
    for j,w in enumerate(B):
        assert [i for i,c in enumerate(H) if not val([c],w)]==[j]
        removed=H[:j]+H[j+1:]
        assert N.raw_verify(N.encode_formula(removed),w[:width(removed)])
        assert not N.raw_verify(raw,w)
        bankchecks+=1
    gw=[x for x in product(range(2),repeat=width(G)) if val(G,x)]
    hw=[x for x in product(range(2),repeat=n+m) if N.raw_verify(raw,x)]
    assert bool(gw)==bool(hw)
    for w in hw:assert not any(w[n:]) and val(G,w[:width(G)])
    for w in gw:
        lift=list(w)+[0]*(n+m-len(w))
        for i in range(width(G),n):lift[i]=1
        assert N.raw_verify(raw,tuple(lift))
    fullchecks+=1

# Common selector CNF with first d coordinates encoding chosen independent
# raw input. Original residual witness transports checked using raw verifier.
def common(Gs):
    d=max(1,(len(Gs)-1).bit_length());D=[];off=d;loc=[]
    for j,G in enumerate(Gs):
        n=width(G);loc.append((off,n))
        mismatch=tuple((i,1-((j>>(d-1-i))&1)) for i in range(d))
        D += [mismatch+tuple((off+i,p) for i,p in c) for c in G]
        off+=n
    for j in range(len(Gs),2**d):
        D.append(tuple((i,1-((j>>(d-1-i))&1)) for i in range(d)))
    D.append(((off-1,0),(off-1,1)))
    return D,loc,d,off
frontier=0
for Gs in product(Fs[:5],repeat=2):
    D,loc,d,off=common(Gs)
    H,B,n,m,F=compileH(D)
    for j,G in enumerate(Gs):
        prefix=tuple((i,(j>>(d-1-i))&1) for i in range(d))
        Q=H+[(p,) for p in prefix]
        raw=N.encode_formula(Q)
        gw=[w for w in product(range(2),repeat=width(G)) if val(G,w)]
        if n+m<=13:
            hw=[w for w in product(range(2),repeat=n+m) if N.raw_verify(raw,w)]
            assert bool(hw)==bool(gw)
            for w in hw:
                a,l=loc[j];assert val(G,w[a:a+l])
        for w in gw:
            lift=[0]*(n+m)
            for i,b in prefix:lift[i]=b
            a,l=loc[j];lift[a:a+l]=w
            for i in range(off,n):lift[i]=1
            assert N.raw_verify(raw,tuple(lift))
        frontier+=1

# Compact exact original native class-mask header scanner.
def tag(b):return ((0,0),(0,1)) if b else ((0,1),(0,0))
T=[N.encode_formula([tag(b)]) for b in (0,1)]
assert len(T[0])==len(T[1])
prefixes=sorted(set(t[:l] for t in T for l in range(len(t))),key=lambda x:(len(x),x))
def makeQuery(H,I,v):
    header=[tag(b) for b in I]
    f=header+[tuple((i+1,p) for i,p in c) for c,b in zip(H,I) if b]+[((v,0),(v,1))]
    return N.encode_formula(f)
# Same number of clauses and code for a SAT/UNSAT pair.
bad,badb,n,m,_=compileH((((0,1),),((0,0),)))
good,goodb,n2,m2,_=compileH((((0,1),),((0,1),)))
assert (n,m,len(bad))==(n2,m2,len(good))
M=len(bad);v=n+m
states=[(j,seen,pre) for j in range(M) for seen in (0,1) for pre in prefixes]
assert states[0]==(0,0,())
ix={s:i for i,s in enumerate(states)};q=len(states)
def row(s,a,w):
    j,seen,pre=states[s]
    if a==0:return N.Row(0,(0,)*5+(2,)+(1,)*5)
    if a==3:return N.Row(q+1,(0,)*5+(1,)+(1,)*5)
    pre=pre+(a-1,)
    if pre in T:
        seen=int(seen or pre==T[0]);j+=1
        if j==M:return N.Row(q if seen else q+1,(0,)*5+(2,)+(1,)*5)
        return N.Row(ix[j,seen,()],(0,)*5+(2,)+(1,)*5)
    if pre not in prefixes:return N.Row(q+1,(0,)*5+(1,)+(1,)*5)
    return N.Row(ix[j,seen,pre],(0,)*5+(2,)+(1,)*5)
rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
assert all(len(t.actions)==11 and max(t.actions)<3 and t.dest<=q+1 for t in rows)
def actual(s,a,w):return rows[N.scan_index(s,a,w)]
runs=nearQ=0
for H,B in ((bad,badb),(good,goodb)):
    for I in product((0,1),repeat=M):
        Q=makeQuery(H,I,v)
        mach=N.Machine(Q,5,q,actual);mach.run(len(Q)+2)
        expect=not all(I)
        assert mach.s==(q if expect else q+1) and mach.t<=len(Q)+2
        runs+=1
        for j,w in enumerate(B):
            actualVal=N.raw_verify(Q,(0,)+w)
            assert actualVal==(not I[j])
            nearQ+=1
        if expect:
            j=I.index(0);assert N.raw_verify(Q,(0,)+B[j])
        else:
            assert all(not N.raw_verify(Q,(0,)+w) for w in B)
            # Original NO rule would be defeated by a valid submitted
            # assignment on the SAT full-query variant.
            if H==good:
                assert any(N.raw_verify(Q,(0,)+w) for w in product(range(2),repeat=v))
            else:assert not any(N.raw_verify(Q,(0,)+w) for w in product(range(2),repeat=v))

# Universal transformed bank-subset tensor nontrivial cut unit pivots.
# row label stays left; each right mask subset J yields distinct one-zero
# words and one common all-ones word when a residual index remains outside.
cuts=0
for Jbit in product((0,1),repeat=M):
    J=[i for i,b in enumerate(Jbit) if b]
    if not J:continue
    support={tuple(int(i!=j) for i in J) for j in range(M)}
    assert len(support)==len(J)+(len(J)<M)
    cuts+=1
print(f"PASS {bankchecks} explicit critical bank clauses; {fullchecks} exact SAT equivalences; {frontier} common arbitrary raw residual cases; {len(rows)} legal native prefix rows; {runs} actual first terminals; {nearQ} bank-mask candidate validity checks; {cuts} transformed cut support/primitive profiles")
