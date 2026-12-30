from collections import Counter
from itertools import product
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(BASE/'C2537_C2544/R2537'),str(BASE/'recovered/C1130_exact_decision_wrapper')]
import native_prefix as R
from native_wrapper1130 import raw_verify
def build(F,n,r):
    rows=[];t=[];s=[];data=list(range(1,2*n+1));v=2*n;m=len(F)
    for copy,Nrep in enumerate((r,r*(m+1))):
        for cl0 in F:
            cl=tuple(x+copy*n for x in cl0)
            for _ in range(Nrep):
                v+=1;tj=v;t.append(v);v+=1;sj=v;s.append(v)
                rows.append((-tj,)+cl);rows.append((-sj,tj));rows.extend((-sj,-l) for l in cl)
    K=len(s)
    chain=list(range(v+1,v+K-2));v+=K-3
    if not chain:rows.append(tuple(s))
    else:
        rows.append((s[0],s[1],chain[0]))
        for i in range(1,len(chain)):rows.append((-chain[i-1],s[i+1],chain[i]))
        rows.append((-chain[-1],s[-2],s[-1]))
    out=[];pads=[]
    for c in rows:
        if len(c)==2:
            v+=1;pads.append(v);out.extend([c+(v,),c+(-v,)])
        else:out.append(c)
    assert all(len(c)==3 and len({abs(x) for x in c})==3 for c in out)
    return out,pads,chain,t,data,s,rows
def normalize(c):
    S=frozenset(c)
    return None if any(-i in S for i in S) else S
def full_step(F,x):
    p={c:a for c,a in F.items() if x in c}
    n={c:a for c,a in F.items() if -x in c}
    out=Counter({c:a for c,a in F.items() if x not in c and -x not in c})
    product_count=sum(p.values())*sum(n.values());before=sum(out.values())+product_count
    for a,u in p.items():
        for b,v in n.items():
            # actual product multiset multiplicities; cleanup only tautological clauses
            c=normalize(tuple(a-{x})+tuple(b-{-x}))
            if c is not None:out[c]+=u*v
    return out,before,product_count
def run(F,n,r):
    rows,pad,chain,t,data,s,base=build(F,n,r);K=len(s)
    # raw encoding check against actual native parser (marker physically included)
    raw=R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
    assert R.parse_raw(raw)==[frozenset(c) for c in rows] or list(map(frozenset,R.parse_raw(raw)))==list(map(frozenset,rows))
    C=Counter(frozenset(c) for c in rows)
    peak=sum(C.values());maxdistinct=len(C);records=[];maxmult=1
    for label,order in [('pad',pad),('chain',chain),('t',t),('data',data)]:
        local=0
        for x in order:
            C,pre,prod=full_step(C,x);peak=max(peak,pre);local=max(local,pre);maxdistinct=max(maxdistinct,len(C));maxmult=max(maxmult,max(C.values(),default=0));assert maxmult<=27
        records.append((label,len(C),sum(C.values()),local))
        if label=='pad':assert C==Counter(frozenset(c) for c in base)
        if label=='chain':assert C[frozenset(s)]==1
    assert C[frozenset(s)]==1
    assert all(C[frozenset((-x,))]==1 for x in s)
    assert all(c==frozenset(s) or c and all(x<0 and -x in s for x in c) for c in C)
    assert sum(C.values())<=K**3+1
    neg=sum(C.values())-1
    m=len(F);expected=0
    for copies in (r,r*(m+1)):
        deg={x:copies*sum(x in c for c in F) for x in range(1,n+1)}
        expected+=copies*sum(__import__("math").prod(deg[x] for x in c) for c in F)
    assert neg==expected
    for i,x in enumerate(s):
        C,pre,prod=full_step(C,x);peak=max(peak,pre);maxdistinct=max(maxdistinct,len(C))
        tail=frozenset(s[i+1:]);assert C[tail]==1
        assert all(c==tail or c and all(v<0 and -v in tail for v in c) for c in C)
    assert C==Counter({frozenset():1})
    print(f'n={n} m={len(F)} r={r} K={K} raw={len(raw)} clauses={len(rows)} multiset peak={peak} distinct max={maxdistinct} negative={neg}/{expected} max clause multiplicity={maxmult} phases={records}')
for F,n,r in [([(1,2)],2,1), ([(1,2)],2,3), ([(1,2),(2,3)],3,2), ([(1,),(1,2),(2,3)],3,2), ([(1,2),(2,3),(1,3)],3,3)]:
    run(F,n,r)
