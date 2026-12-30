"""Paid literal (K+1)-copy difference selector and Resolution-DAG menu extraction.
DP certificate producer used only for finite fixtures; extraction takes one proof."""
from itertools import product, combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify
def cl(xs): return frozenset(xs)
def pos(v): return (v,True)
def neg(v): return (v,False)
def res(a,b,v):
    assert pos(v) in a and neg(v) in b
    return (a-{pos(v)}) | (b-{neg(v)})
def verify(F,P):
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
def make_U(A,n,J,K):
    q=K+1
    H=[cl((i*n+v,b) for v,b in c) for i in range(q) for c in A]
    slots={};start=q*n
    for i,j in combinations(range(q),2):
        block=[]
        for l in range(len(J)):
            for b in (False,True):
                s=start+len(slots);slots[(i,j,l,b)]=s;block.append(pos(s))
                H.extend([cl([neg(s),(i*n+J[l],b)]),cl([neg(s),(j*n+J[l],not b)])])
        H.append(cl(block))
    return H,slots
def taut(c):return any((v,not b) in c for v,b in c)
def dp_refute(H,order):
    P=[('ax',i,c) for i,c in enumerate(H)]
    active={c:i for i,c in enumerate(H) if not taut(c)}
    for v in order:
        pp=[(c,i) for c,i in active.items() if pos(v) in c]
        nn=[(c,i) for c,i in active.items() if neg(v) in c]
        active={c:i for c,i in active.items() if pos(v) not in c and neg(v) not in c}
        for a,i in pp:
            for b,j in nn:
                c=res(a,b,v)
                if taut(c) or c in active:continue
                idx=len(P);P.append(('r',i,j,v,c));active[c]=idx
                if not c:verify(H,P);return P
        # Exact subsumption: retained stronger clauses only.
        aa={}
        for c in sorted(active,key=lambda c:(len(c),sorted(c))):
            if not any(a<=c for a in aa):aa[c]=active[c]
        active=aa
    raise AssertionError('no refutation')
# Literal restriction from R2841, retaining subclauses with real parent IDs.
def restrict(F,P,r):
    H=[]; axmap={}
    def assign(c):
        if any(v in r and r[v]==b for v,b in c):return None
        return cl((v,b) for v,b in c if v not in r)
    for i,c in enumerate(F):
        z=assign(c)
        if z is not None: axmap[i]=len(H);H.append(z)
    old=verify(F,P);new=[];mapid={}
    def emit(row):
        new.append(row);return len(new)-1
    for k,p in enumerate(P):
        c=assign(old[k])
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
    new=new[:mapid[len(P)-1]+1];verify(H,new)
    return H,new
def empty_side(H,P,n,q):
    C=verify(H,P);labels=[]
    for k,p in enumerate(P):
        if p[0]=='ax':
            s=next(iter(C[k]))[0]//n if C[k] else 0
            assert all(v//n==s for v,b in C[k]) and s<q
        else:
            _,a,b,v,_=p
            assert labels[a]==labels[b];s=labels[a]
        labels.append(s)
    s=labels[-1]
    # Rebuild a verified side-only DAG (not merely classify a clause).
    ans=[];rep={}
    for i,p in enumerate(P):
        if labels[i]!=s:continue
        if p[0]=='ax':row=p
        else:
            _,a,b,v,c=p;row=('r',rep[a],rep[b],v,c)
        rep[i]=len(ans);ans.append(row)
    verify(H,ans)
    return s,ans
def from_proof(A,n,J,K,H,slots,P):
    front=[()];tests=[]
    for l in range(1,len(J)+1):
        front=[p+(b,) for p in front for b in (False,True)]
        while len(front)>K:
            prefixes=front[:K+1]
            assert len(set(prefixes))==K+1
            r={s:False for s in slots.values()}
            for i,j in combinations(range(K+1),2):
                v=next(v for v in range(l) if prefixes[i][v]!=prefixes[j][v])
                r[slots[i,j,v,prefixes[i][v]]]=True
            H1,P1=restrict(H,P,r)
            side,sideproof=empty_side(H1,P1,n,K+1)
            pref=prefixes[side];tests.append((pref,len(P1),len(sideproof)))
            front.remove(pref)
        assert len(front)<=K
    return front,tests

# Genuine projection CNFs: A can contain arbitrary additional hidden variables.
fixtures=[
    ('one',2,[[(0,True)],[(1,False)]],[0,1],1),
    ('two-equal',3,[[(0,False),(1,True)],[(0,True),(1,False)],[(1,False),(2,True)],[(1,True),(2,False)]],[0,1,2],2),
    ('three',3,[[(0,False),(1,False)]],[0,1],3),
    ('two-proj-hidden',4,[[(0,False),(2,True)],[(0,True),(2,False)]],[0,2],2),
    ('empty-valid',2,[[(0,True)],[(0,False)]],[0,1],2),
]
totchecks=totproof=totprune=totrestrict=totraw=0
for label,n,clauses,J,K in fixtures:
    A=list(map(cl,clauses))
    # Make all hidden variable names present, without changing satisfiability.
    A.extend(cl([pos(v),neg(v)]) for v in range(n))
    F=encode_formula([sorted(c) for c in A]);S=set()
    for x in product((False,True),repeat=n):
        actual=all(any(x[v]==b for v,b in c) for c in A)
        assert bool(raw_verify(F,x))==actual;totchecks+=1
        if actual:S.add(tuple(x[v] for v in J))
    assert len(S)<=K
    H,slots=make_U(A,n,J,K)
    U=encode_formula([sorted(c) for c in H]);q=(K+1)*n+len(slots)
    assert not raw_verify(U,[False]*q);totchecks+=1
    P=dp_refute(H,list(slots.values())+list(range((K+1)*n)))
    menu,tests=from_proof(A,n,J,K,H,slots,P)
    for pref,_,_ in tests:
        assert not any(s[:len(pref)]==pref for s in S)
    assert S<=set(menu) and len(menu)<=K
    print(label,'outputs',len(S),'menu',len(menu),'proof DAG',len(P),'pruned',len(tests),
          'restricted lines',sum(x[1] for x in tests),'actual raw U bits',len(U))
    totproof+=len(P);totprune+=len(tests);totrestrict+=sum(x[1] for x in tests);totraw+=len(U)
print('native raw checks',totchecks,'proof lines',totproof,'pruned prefixes',totprune,
      'checked restricted lines',totrestrict,'raw U bits',totraw)
