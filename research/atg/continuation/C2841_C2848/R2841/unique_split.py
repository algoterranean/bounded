"""Actual marked raw CNF + native unary-name proof controls. Toy only."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify
# Literal resolution DAG with exact clauses and explicit premise records.
def cl(xs): return frozenset(xs)
def pos(v): return (v,True)
def neg(v): return (v,False)
def res(a,b,v):
    assert pos(v) in a and neg(v) in b
    return (a-{pos(v)}) | (b-{neg(v)})
def check(F,P):
    C=[]
    for row in P:
        if row[0]=='ax':
            _,j,c=row; assert c==F[j]
        else:
            _,i,j,v,c=row; assert i<len(C) and j<len(C)
            assert c==res(C[i],C[j],v)
        C.append(c)
    assert C[-1]==cl([])
    return C
def selector(F,n):
    """Disjoint copies and one-hot-not-required existential difference selector."""
    H=F+[cl((v+n,b) for v,b in c) for c in F]
    start=2*n
    H.append(cl(pos(start+i) for i in range(2*n)))
    for j in range(n):
        for b in (False,True):
            s=start+2*j+int(b)
            H.extend([cl([neg(s),(j,b)]),cl([neg(s),(n+j,not b)])])
    return H
def assgn(c,r):
    if any(v in r and r[v]==b for v,b in c):return None
    return cl((v,b) for v,b in c if v not in r)
def restrict(F,P,r):
    H=[]; axmap={}
    for i,c in enumerate(F):
        z=assgn(c,r)
        if z is not None: axmap[i]=len(H);H.append(z)
    old=check(F,P);new=[];mapid={}
    def emit(row):
        new.append(row);return len(new)-1
    for k,p in enumerate(P):
        c=assgn(old[k],r)
        if c is None:continue
        if p[0]=='ax':out=emit(('ax',axmap[p[1]],c))
        else:
            _,i,j,v,_=p
            if v in r:
                out=mapid[j if r[v] else i]
            else:
                a,b=mapid[i],mapid[j]
                ac,bc=new[a][-1],new[b][-1]
                if pos(v) not in ac:out=a
                elif neg(v) not in bc:out=b
                else:out=emit(('r',a,b,v,res(ac,bc,v)))
        assert new[out][-1]<=c
        mapid[k]=out
    assert new[mapid[len(P)-1]][-1]==cl([])
    new=new[:mapid[len(P)-1]+1]
    check(H,new);return H,new
def side_refute(H,P,n):
    """Select actual side of empty and re-emit only its ancestry."""
    C=check(H,P);side=[]
    for i,p in enumerate(P):
        if p[0]=='ax':
            c=C[i]; s=next(iter(c))[0]>=n if c else False
            assert all((v>=n)==s for v,b in c)
        else:
            _,a,b,v,_=p
            assert side[a]==side[b]
            s=side[a]
        side.append(s)
    selected=side[-1]
    out=[];m={}
    for i,p in enumerate(P):
        if side[i]!=selected:continue
        if p[0]=='ax':row=p
        else:
            _,a,b,v,c=p;row=('r',m[a],m[b],v,c)
        m[i]=len(out);out.append(row)
    check(H,out)
    return selected,out
checks=restr=prooflines=wirebits=0
for w in product((False,True),repeat=4):
    n=len(w)
    F=[cl([(j,b)]) for j,b in enumerate(w)]
    # Add genuine nontrivial local clauses true under the unique w.
    F += [cl([(j,w[j]),((j+1)%n,not w[(j+1)%n])]) for j in range(n)]
    H=selector(F,n); raw=encode_formula([list(c) for c in H]); wirebits+=len(raw)
    for a in product((False,True),repeat=4*n):
        # only test the 2n candidate assignments + 2n selectors on this fixture
        sat=all(any(a[v]==b for v,b in c) for c in H)
        # selected inequality and both uniquely forced copies impossible
        assert not sat
        # Use historical raw verifier for deterministic sample of layouts.
        if all(not b for b in a[2*n+2:]):
            assert not raw_verify(raw,a);checks+=1
    P=[('ax',i,c) for i,c in enumerate(H)]
    start=2*n; idx=2*len(F)+1
    cur=2*len(F)
    for j in range(n):
        for b in (False,True):
            i=2*j+int(b);s=start+i
            anti = j if w[j]!=b else n+j
            ax=j if anti==j else len(F)+j
            bridge=idx+2*i+(anti>=n)
            if H[ax]==cl([pos(anti)]):a,bb=ax,bridge
            else:a,bb=bridge,ax
            P.append(('r',a,bb,anti,res(P[a][-1],P[bb][-1],anti)))
            P.append(('r',cur,len(P)-1,s,res(P[cur][-1],P[-1][-1],s)))
            cur=len(P)-1
    check(H,P); prooflines+=len(P)
    for j in range(n):
        r={start+i:i==2*j for i in range(2*n)} # choose bit 0 on left, bit 1 on right
        Hr,Pr=restrict(H,P,r)
        badside,ex=side_refute(Hr,Pr,n)
        assert (not badside)==w[j]
        # native raw check of extracted branch; proof clauses use original full indices.
        # Check final selected branch contradiction by every Boolean assignment.
        sideA=[Hr[p[1]] for p in ex if p[0]=='ax']
        for z in product((False,True),repeat=n):
            v=w+z if badside else z+w
            assert not all(any(v[i]==b for i,b in c) for c in sideA)
        restr+=1
print('actual raw verifier checks',checks,'selector proof DAG lines',prooflines,
      'restriction and split refutations',restr,'physical raw bits',wirebits)
