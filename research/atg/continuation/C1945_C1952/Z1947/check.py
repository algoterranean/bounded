"""Actual raw seed-space #SAT via bounded Boolean dependencies and
integer inclusion-exclusion of long-clause falsification events.
Tiny seed exhaustive count is a finite oracle, not published #kSAT.
"""
from pathlib import Path
import importlib.util,sys,itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1937_C1944/Z1939/check.py'
# Load previous genuine raw dependency functions without their controls.
ns={'__file__':str(p),'__name__':'z1939_support'}
exec(p.read_text().split('for _ in range(100):')[0],ns)
a=ns['a'];extract=ns['extract'];deps=ns['deps'];plan=ns['plan']
rng=random.Random(1947)
S=dict(fixtures=0,rawbits=0,seed_total=0,raw_variable_total=0,
       bounded_bit_tables=0,legality_tables=0,wide_events=0,
       max_dict=0,dict_merges=0,dict_zero=0,contradictory_merges=0,
       affine_semantic_merges=0,count_calls=0,seed_counts=0,
       actual_lifts=0,search_pins=0,oracle_checks=0,strict_profile_gain=0)
def clause(ids,accept):
    return tuple(tuple((i,1-b) for i,b in zip(ids,x)) for x in itertools.product((0,1),repeat=len(ids)) if not accept(x))
def table(sup,fn):
    sup=tuple(sup);T={z:fn(dict(zip(sup,z))) for z in itertools.product((0,1),repeat=len(sup))}
    # Delete actual inessential coordinates exactly.
    for j in reversed(range(len(sup))):
        if all(T[z]==T[z[:j]+(1-z[j],)+z[j+1:]] for z in T):
            T={z[:j]+z[j+1:]:v for z,v in T.items()};sup=sup[:j]+sup[j+1:]
    return sup,T
def ev(T,s):
    I,R=T;return R[tuple(s[i] for i in I)]
def eq_aff(T,b):
    I,R=T;k=len(I);c=R[(0,)*k];lin=[]
    for j in range(k):lin.append(R[tuple(int(i==j) for i in range(k))]^c)
    if not all(v==(c^(sum(a*b for a,b in zip(lin,z))%2)) for z,v in R.items()):return None
    return sum(1<<i for i,a in zip(I,lin) if a),c^b
def cnf_pred(T,b):
    I,R=T
    return set(tuple((i,1-v) for i,v in zip(I,z)) for z,y in R.items() if y!=b)
def rref(rows):
    D={}
    for x,b in rows:
        while x:
            j=x.bit_length()-1
            if j in D:y,c=D[j];x^=y;b^=c
            else:
                D[j]=x,b
                for k,(y,c) in list(D.items()):
                    if k!=j and (y>>j)&1:D[k]=y^x,c^b
                break
        else:
            if b:return None
    # Above insertion with previous high pivots can leave lower pivots in
    # a new row. Canonical full elimination eliminates every other pivot.
    for j in sorted(D):
        x,b=D[j]
        for k,(y,c) in list(D.items()):
            if k!=j and (y>>j)&1:D[k]=y^x,c^b
    return tuple(sorted(D.values()))
def canon(nonlin,A):
    rr=rref(A)
    if rr is None or () in nonlin:return None
    # Nonlinear clause sets exact canonical raw seed constraints.
    return frozenset(nonlin),rr
def compile(F,k):
    vs,sy=extract(F)
    if sy is None:return None
    FD=deps(F,vs)
    if FD is None:return None
    n=len(vs)
    seed,steps=min((plan(sy,n,FD,sorted(range(n),key=lambda j:vs[j])),plan(sy,n,FD,list(range(n)))),key=lambda x:len(x[0]))
    g=len(seed);T={};B0=set();legal=[]
    for ty,x in steps:
        if ty=='seed':
            j=x;z=seed.index(j);T[j]=((z,),{(0,):0,(1,):1})
            continue
        pred,j,R=x;U=tuple(sorted(set().union(*(set(T[i][0]) for i in pred))))
        if len(U)>4*k:return None
        def local(s):return tuple(ev(T[i],s) for i in pred)
        V=table(U,lambda s:R.get(local(s),0))
        L=table(U,lambda s:int(local(s) in R))
        if len(V[0])>k or len(L[0])>k:return None
        T[j]=V;legal.append(L);B0|=cnf_pred(L,1)
        S['bounded_bit_tables']+=1;S['legality_tables']+=1
    loc={v:i for i,v in enumerate(vs)};events=[]
    for C in a.parse(F):
        # Clause acceptance after exact deterministic seed substitution.
        U=tuple(sorted(set().union(*(set(T[loc[v]][0]) for v,b in C))))
        if len(U)<=k:
            Q=table(U,lambda s:int(any(ev(T[loc[v]],s)==b for v,b in C)))
            B0|=cnf_pred(Q,1);continue
        # Bad event = EVERY literal false; each condition has bounded seed
        # support even if their union is huge. Separate affine predicates.
        NL=set();AA=[];rep=set()
        for v,b in C:
            Q=T[loc[v]];c=cnf_pred(Q,1-b);rep|=c
            e=eq_aff(Q,1-b)
            if e is None:NL|=c
            else:AA.append(e)
        key=canon(NL,AA)
        if key is None:continue
        events.append((key,frozenset(rep)));S['wide_events']+=1
    return vs,g,T,legal,frozenset(B0),events
def good(C,s):
    return all(any(s[i]==b for i,b in cl) for cl in C)
def dictionary(events,g):
    D={(frozenset(),()):(1,frozenset())}
    for (NL,AA),Erep in events:
        new=dict(D)
        for (N,A),(coeff,rep) in D.items():
            key=canon(set(N)|set(NL),A+AA)
            if key is None:S['contradictory_merges']+=1;continue
            nxt=rep|Erep
            if key in new:
                q,old=new[key];S['dict_merges']+=1
                if old!=nxt:
                    # Genuine equivalent affine events may have distinct
                    # original short-clause reps; check finite oracle.
                    for s in itertools.product((0,1),repeat=g):assert good(old,s)==good(nxt,s)
                    S['affine_semantic_merges']+=1
                q-=coeff
                if q:new[key]=(q,old)
                else:del new[key];S['dict_zero']+=1
            else:new[key]=(-coeff,nxt)
        D=new;S['max_dict']=max(S['max_dict'],len(D))
    return D
def lift(F,desc,s):
    vs,g,T,L,B,E=desc
    if not all(ev(q,s)==1 for q in L):return None
    w=[0]*a.width(a.parse(F))
    for i,v in enumerate(vs):w[v]=ev(T[i],s)
    W=a.mark(w)
    return W if a.verify(F,W) else None
def count(desc,D,pins=()):
    vs,g,T,L,B,E=desc;n=0
    for c,C in D.values():
        Q=B|C|set(((i,b),) for i,b in pins)
        # actual tiny raw fixed-width seed formula; no wide clauses.
        assert all(len(cl)<=3 for cl in Q)
        G=a.encode(tuple(sorted(Q))+tuple(((i,0),(i,1)) for i in range(g)))
        ct=sum(a.verify(G,a.mark(w)) for w in itertools.product((0,1),repeat=g))
        n+=c*ct;S['count_calls']+=1
    return n
def audit(F,k,truth=None):
    desc=compile(F,k);assert desc is not None
    vs,g,T,L,B,E=desc;D=dictionary(E,g)
    expected={w for s in itertools.product((0,1),repeat=g) if (w:=lift(F,desc,s)) is not None}
    if truth is not None:assert expected==truth
    assert count(desc,D)==len(expected);S['oracle_checks']+=1;S['seed_counts']+=len(expected)
    if len(D)<2**len(E):S['strict_profile_gain']+=1
    pins=[]
    if expected:
        for i in range(g):
            z=count(desc,D,pins+[(i,0)])
            pins.append((i,int(z==0)));S['search_pins']+=1
        w=lift(F,desc,tuple(b for i,b in pins));assert w in expected;S['actual_lifts']+=1
    S['fixtures']+=1;S['rawbits']+=len(F);S['seed_total']+=g;S['raw_variable_total']+=len(vs)
# Raw width unrestricted; arrays small only for exhaustive control.
for _ in range(30):
    g=4;C=[]
    for j in range(rng.randrange(1,8)):
        V=rng.sample(range(g),rng.randrange(1,g+1));C.append(tuple((i,rng.randrange(2)) for i in V))
    C.extend(((i,0),(i,1)) for i in range(g))
    F=a.encode(tuple(C));truth={a.mark(s) for s in itertools.product((0,1),repeat=g) if a.verify(F,a.mark(s))}
    # compile may detect actual empty group; skip independently checked UNSAT.
    if extract(F)[1] is not None and deps(F,extract(F)[0]) is not None:audit(F,3,truth)
# Genuine large deterministic trace of repeated XOR copies and nonlinear
# AND gates, each with bounded seed support. Different wide actual clauses
# have same affine falsification space despite distinct local representatives:
# x0=0,x1=0,x2=0,x3=0 versus (x0 xor x1)=0,x1=0,x2=0,x3=0.
for repeats in (2,4,8,12):
    C=[];g=4;N=g;copies=[];gates=[]
    for j in range(repeats):
        row=[]
        for i in range(4):
            v=N;N+=1
            if i==0 and j%2:
                C.extend(clause((0,1,v),lambda z:z[2]==(z[0]^z[1])))
                gates.append((v,(0,1),lambda z:z[0]^z[1]))
            else:
                C.extend(clause((i,v),lambda z:z[1]==z[0]))
                gates.append((v,(i,),lambda z:z[0]))
            row.append(v)
        copies.append(row)
        C.append(tuple((v,1) for v in row))
    v=N;N+=1;C.extend(clause((0,1,v),lambda z:z[2]==(z[0]&z[1])))
    gates.append((v,(0,1),lambda z:z[0]&z[1]))
    C.append(((v,1),(2,1),(3,1)))
    C.extend(((i,0),(i,1)) for i in range(g))
    F=a.encode(tuple(C));truth=set()
    for s in itertools.product((0,1),repeat=g):
        w=list(s)+[0]*(N-g)
        for v,I,fn in gates:w[v]=fn(tuple(w[i] for i in I))
        W=a.mark(w)
        if a.verify(F,W):truth.add(W)
    audit(F,3,truth)
print(S)
