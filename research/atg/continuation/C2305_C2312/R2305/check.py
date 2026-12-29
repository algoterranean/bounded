"""R2305: source-short escape and actual raw Hamming error-matrix calibration."""
from pathlib import Path
from fractions import Fraction as Fr
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q,N
def key(w):return enc([[(i,v)] for i,v in enumerate(w)])
def bits(i,b):return tuple(map(int,format(i,f'0{b}b')))
def error(w,v):return sum(x!=y for x,y in zip(w,v)) if len(w)==len(v) else 1
def rank(A):
    A=[list(map(Fr,a)) for a in A];r=0
    for j in range(len(A[0]) if A else 0):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r]; z=A[r][j]
        A[r]=[x/z for x in A[r]]
        for k in range(r+1,len(A)):
            z=A[k][j]
            if z:A[k]=[x-z*y for x,y in zip(A[k],A[r])]
        r+=1
        if r==len(A):break
    return r
def escape(A):
    E,ep,u=compile_portfolio(A)
    q,rs=ep;assert E.index(0)==q and q>=len(A)
    b=q.bit_length()
    # No use of A in the W query selection: only parse q and physically simulate E.
    for i in range(q+1):
        w=bits(i,b);F=key(w);raw=tuple(Q.unmark(F))
        M=N.Machine(raw,5,q,lambda s,a,z:rs[N.scan_index(s,a,z)])
        M.run(2*q*(len(raw)+2)+1)
        assert M.s>=q
        if M.s==q+1:break
    else:raise AssertionError('all distinct keys covered despite q>=slot count')
    assert Q.val(F,Q.mark(w)) and all(not Q.val(F,Q.mark(v)) for v in A)
    z,hit,t=run_portfolio(E,ep,u,A,F)
    assert hit is None and not Q.qcheck(E,u,F,Q.mark(w),z,ep)
    return q,b,w,F,len(z),i+1
rows=[];qbits=trials=0
for A in [(),((),),((0,),),((1,),),((0,1),),((0,), (1,)),((0,)*10,)]:
    q,b,w,F,sz,k=escape(A);rows.append((w,F));qbits+=sz;trials+=k
    print('short escape actual portfolio',A,'q',q,'b',b,'selected',w,'candidate key trials',k,'full Q bits',sz,flush=True)
print('actual short-escape native full packets',len(rows),'packet bits',qbits,'physical candidate trials',trials,flush=True)
# Literal same-width raw unit keys and Hamming count factor; this is a matrix of actual Val,
# not a winning ordinary W. All Boolean words. Mixed widths mismatch penalty one.
words=[w for b in range(1,7) for w in product((0,1),repeat=b)]
forms=[key(w) for w in words]
checks=0
for x,F in zip(words,forms):
    for y in words:
        e=error(x,y); actual=int(Q.val(F,Q.mark(y)))
        assert actual==(e==0)
        if len(x)==len(y):
            assert e==sum(x)+sum(y)-2*sum(a*b for a,b in zip(x,y))
        checks+=1
print('actual cross-Val / Hamming comparisons',checks,flush=True)
W=list(product((0,1),repeat=2));assert all(error(x,W[0])+error(x,W[3])==error(x,W[1])+error(x,W[2]) for x in W)
assert all(Q.val(key(x),Q.mark(y))==(x==y) for x in W for y in W)
print('actual four-word count subset collision verified',flush=True)
for b in range(1,7):
    W=[x for x in words if len(x)==b]; E=[[error(x,y) for y in W] for x in W]
    r=rank(E); assert r<=b+2
    # Val = identity; GLN half-identity obstruction cannot be inferred merely from low count rank.
    assert all((e==0)==(i==j) for i,row in enumerate(E) for j,e in enumerate(row))
    print('raw unit-key block width',b,'N',len(W),'count rank',r,'Val rank',len(W),flush=True)
# Generic exact finite packing and q-exception control; no claim physical proof W for the gap.
from random import Random
rng=Random(2305);cover_checks=0
for _ in range(30):
    # Integer errors; each row has a selected zero and maybe one exceptional invalid zero.
    # Each column is 4 bits; row-local counts from a linear factor plus exceptions in semantic flags.
    U=[tuple(rng.randrange(3) for _ in range(4)) for i in range(8)]
    V=list(product(range(2),repeat=4));C=[[sum(a*b for a,b in zip(u,v)) for v in V] for u in U]
    badzeros=[next(i for i,e in enumerate(row) if e==0) for row in C]
    # add duplicate zero word to ensure each row has at least one non-exception zero.
    C=[row+[row[0]] for row in C];remaining=list(range(len(V)+1));pick=[]
    for _ in range(2):
        sel=[]
        for j in remaining:
            if all(max(abs(row[j]-row[k]) for row in C)>=1 for k in sel):sel.append(j)
        assert all(any(max(abs(row[j]-row[k]) for row in C)<1 for k in sel) for j in remaining)
        pick+=sel;remaining=[j for j in remaining if j not in sel]
    assert all(any(row[j]==0 and j!=b for j in pick) for row,b in zip(C,badzeros))
    cover_checks+=len(C)
print('exact gap packing q=1 row cover controls',cover_checks,flush=True)
# Raw arbitrary legal CNF clause falsifier expansion, actual matching-width Val.
# Include tautologies to pay width; duplicate literals/empty clauses are genuine.
rng=Random(23051); cnfchecks=0
for d in range(1,7):
    for _ in range(12):
        cs=[tuple((rng.randrange(d),rng.randrange(2)) for _ in range(rng.randrange(5))) for _ in range(rng.randrange(5))]
        cs+= [((d-1,0),(d-1,1))]
        F=enc(cs);coeff={}
        for C in cs:
            pos={i for i,s in C if s==1};neg={i for i,s in C if s==0}
            if pos&neg:continue
            P=sorted(pos)
            for T in product((0,1),repeat=len(P)):
                mon=frozenset(neg|{i for i,t in zip(P,T) if t})
                coeff[mon]=coeff.get(mon,0)+(-1)**sum(T)
        assert all(abs(v)<=len(cs) for v in coeff.values())
        for y in product((0,1),repeat=d):
            e=sum(not any(y[i]==s for i,s in C) for C in cs)
            ef=sum(v*int(all(y[i] for i in mon)) for mon,v in coeff.items())
            assert e==ef and (e==0)==bool(Q.val(F,Q.mark(y)))
            cnfchecks+=1
print('actual general raw CNF local monomial/error comparisons',cnfchecks,flush=True)
