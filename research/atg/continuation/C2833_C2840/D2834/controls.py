from itertools import product,combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify

def onehot(g):return [[(x,True) for x in g]]+ [[(a,False),(b,False)] for a,b in combinations(g,2)]
def recognize(F):
    cs={frozenset(c) for c in F}; triples=[]
    for c in cs:
        if len(c)!=3 or not all(s for _,s in c):continue
        g=tuple(sorted(i for i,s in c))
        if all(frozenset(((a,False),(b,False))) in cs for a,b in combinations(g,2)):
            triples.append(g)
    owner={};P={}
    for g in sorted(triples):
        if any(i in owner for i in g):return None
        P[g]=3
        for i in g:owner[i]=(g,g.index(i))
    for c in F:
        for i,s in c:
            if i not in owner:owner[i]=((i,),None);P[(i,)]=2
    return owner,P

def cover(E,k):
    if not E:return set()
    if k==0:return None
    for a in min(E):
        B=cover({e for e in E if a not in e},k-1)
        if B is not None:return {a}|B
    return None

def affine(F,owner,P,p,ass,cap=4):
    groups={}
    for c in F:
        if any(i in ass and ass[i]==s for i,s in c):continue
        left=[(i,s) for i,s in c if i not in ass]
        if not left:return None
        sc=tuple(sorted({owner[i][0] for i,s in left}))
        assert len({P[g] for g in sc})==1
        if P[sc[0]]!=p:continue
        groups.setdefault(sc,[]).append(left)
    eq=[];vs=sorted({g for sc in groups for g in sc})
    for sc,cs in groups.items():
        if len(sc)>cap:return 'unknown'
        def calc(a,i):
            g,j=owner[i];x=a[sc.index(g)]
            return bool(x) if j is None else x==j
        R=[a for a in product(range(p),repeat=len(sc)) if all(any(calc(a,i)==s for i,s in c) for c in cs)]
        if not R:return None
        Q=[]
        for coeff in product(range(p),repeat=len(sc)):
            vals={sum(x*y for x,y in zip(a,coeff))%p for a in R}
            if len(vals)==1:Q.append((coeff,next(iter(vals))))
        if set(R)!={a for a in product(range(p),repeat=len(sc)) if all(sum(x*y for x,y in zip(a,b))%p==v for b,v in Q)}:return 'unknown'
        for co,b in Q:
            row=[0]*len(vs)
            for g,x in zip(sc,co):row[vs.index(g)]=x
            eq.append((row,b))
    piv={}
    for row,b in eq:
        while any(row):
            i=next(j for j,x in enumerate(row) if x)
            if i not in piv:
                z=pow(row[i],-1,p);piv[i]=([x*z%p for x in row],b*z%p);break
            v=row[i];old,c=piv[i];row=[(x-v*y)%p for x,y in zip(row,old)];b=(b-v*c)%p
        else:
            if b:return None
    val=[0]*len(vs)
    for i,(row,b) in sorted(piv.items(),reverse=True):val[i]=(b-sum(x*y for x,y in zip(row,val)))%p
    return dict(zip(vs,val))

def solve(F,k,units):
    rec=recognize(F)
    if rec is None:return 'unknown'
    owner,P=rec
    mandatory={owner[i][0] for i in units if P[owner[i][0]]==3}
    if len(mandatory)>k:return 'unknown'
    E=set()
    for c in F:
        sc={owner[i][0] for i,s in c}-mandatory
        E.update(tuple(sorted((x,y))) for x,y in combinations(sc,2) if P[x]!=P[y])
    C=cover(E,k-len(mandatory))
    if C is None:return 'unknown'
    S=sorted(C|mandatory);witness=None
    for vals in product(*(range(P[g]) for g in S)):
        ass={}
        for g,v in zip(S,vals):
            for i in g:ass[i]=bool(v) if len(g)==1 else v==g.index(i)
        # classify all branches without assuming compatibility with units;
        # unit conditions can only intersect affine F2 relation.
        H=F+[[(i,s)] for i,s in units.items()]
        v2=affine(H,owner,P,2,ass);v3=affine(H,owner,P,3,ass)
        if 'unknown' in (v2,v3):return 'unknown'
        if v2 is None or v3 is None:continue
        values=v2|v3
        for g in P:
            if g in S:continue
            v=values.get(g,0)
            for i in g:ass[i]=bool(v) if len(g)==1 else v==g.index(i)
        a=tuple(ass[i] for i in range(max(ass)+1))
        assert raw_verify(encode_formula(H),a)
        witness=a
    return witness

# x=0 F2 selector, x=1 F2 partner; two F3 onehot groups.
A=(2,3,4);B=(5,6,7);count=0;sat=0
for t0,t1,r in product(range(3),range(3),range(2)):
    F=onehot(A)+onehot(B)
    F += [[(0,not bool(i)),(1,not bool(j))] for i,j in product(range(2),repeat=2) if i^j!=r]
    for sel,t in enumerate((t0,t1)):
        F += [[(0,not bool(sel)),(A[i],False),(B[j],False)] for i,j in product(range(3),repeat=2) if (i+j)%3!=t]
    for boundary in ({},{A[0]:True},{A[0]:False},{B[1]:True},{0:False,A[2]:False},{A[0]:True,A[1]:True}):
        H=F+[[(i,b)] for i,b in boundary.items()]
        correct=any(raw_verify(encode_formula(H),a) for a in product((0,1),repeat=8))
        ans=solve(F,2,boundary);assert ans!='unknown'
        assert (ans is not None)==correct
        if ans is not None:assert raw_verify(encode_formula(H),ans);sat+=1
        count+=1
print(f'PASS {count} mixed-place separator/boundary cases, {sat} actual raw verified satisfying assignments')
