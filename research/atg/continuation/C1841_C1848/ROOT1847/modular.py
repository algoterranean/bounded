from itertools import product
from collections import defaultdict
from random import Random
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form
rng=Random(184706)

def hnf(rows,D,q):
    return hermite_normal_form((Matrix(rows).T if rows else Matrix.zeros(D,0)).row_join(q*eye(D)))

def member(H,v):
    return all(x.q==1 for x in H.inv()*Matrix(v))

# Validate lattice equivalence over small composite rings against explicit residue closure.
mc=0;strict=0
for q in (4,6,8,9,10,12,15):
    for _ in range(20):
        D=2;n=5;rows=[];closure={(0,)*D}
        for i in range(n):
            v=tuple(rng.randrange(q) for _ in range(D))
            if not member(hnf(rows,D,q),v):rows.append(v);strict+=1
            closure={tuple((a+k*b)%q for a,b in zip(old,v)) for old in closure for k in range(q)}
            H=hnf(rows,D,q)
            for x in product(range(q),repeat=D):
                assert member(H,x)==(x in closure);mc+=1
            assert 2**len(rows)<=len(closure)<=q**D
print('exact composite lattice membership controls:',mc,'strict actual generator additions:',strict)

# Actual tree of two child regions each consisting of two factors, edges form cycle.
# Repeated literal bits include both within-child and between-child occurrences.
# Use ring arithmetic and HNF for labelled closure at all cuts, not GF2 arithmetic.
N=4;edges=((0,1),(1,2),(2,3),(0,3));scopes=((0,1),(1,2),(0,3),(2,3));inc=[tuple(i for i,e in enumerate(edges) if v in e) for v in range(N)]
co=lambda E:tuple(product((0,1),repeat=len(E)))

def info(S):
    S=set(S);V=set().union(*(set(scopes[i]) for i in S));outside=set(range(N))-S;O=set().union(*(set(scopes[i]) for i in outside));E=tuple(i for i,(u,v) in enumerate(edges) if (u in S)!=(v in S));J=tuple(i for i,(u,v) in enumerate(edges) if u in S and v in S)
    return tuple(sorted(V)),tuple(sorted(V&O)),E,J

def brute(tab,S,x,q):
    _,_,E,J=info(S);out=[]
    for a in co(E):
        val=0
        for b in co(J):
            bind=dict(zip(E,a))|dict(zip(J,b));v=1
            for i in S:v=v*tab[i][tuple(x[j] for j in scopes[i]),tuple(bind[j] for j in inc[i])]%q
            val=(val+v)%q
        out.append(val)
    return tuple(out)

controls=0;joins=0;zero=0;fixtures=0
for q in (4,6,8,9,12,15):
    for _ in range(20):
        tab=[{(a,b):rng.randrange(q) if _%4 else q//2*(rng.randrange(2)) for a in co(scopes[i]) for b in co(inc[i])} for i in range(N)]
        def build(t):
            global controls,joins
            if isinstance(t,int):
                S=(t,);V,I,E,_=info(S);C=[(dict(zip(V,x)),brute(tab,S,dict(zip(V,x)),q)) for x in co(V)]
            else:
                Sa,RA=build(t[0]);Sb,RB=build(t[1]);S=Sa+Sb;V,I,E,_=info(S);Ea=info(Sa)[2];Eb=info(Sb)[2];shared=set(Ea)&set(Eb);ix={c:i for i,c in enumerate(co(E))};C=[]
                for a,va in RA:
                    for b,vb in RB:
                        if any(a[i]!=b[i] for i in a.keys()&b.keys()):continue
                        w=[0]*len(ix)
                        for k,ia in enumerate(co(Ea)):
                            da=dict(zip(Ea,ia))
                            for j,ib in enumerate(co(Eb)):
                                db=dict(zip(Eb,ib))
                                if any(da[e]!=db[e] for e in shared):continue
                                d=da|db;i=ix[tuple(d[e] for e in E)];w[i]=(w[i]+va[k]*vb[j])%q
                        C.append((a|b,tuple(w)));joins+=1
            groups=defaultdict(list);R=[];H={};D=len(co(E))
            for x,v in C:
                assert v==brute(tab,S,x,q)
                tag=tuple(x[i] for i in I)
                if tag not in H:H[tag]=q*eye(D)
                if not member(H[tag],v):groups[tag].append(v);H[tag]=hnf(groups[tag],D,q);R.append((x,v))
            for x in co(V):
                word=dict(zip(V,x));tag=tuple(word[i] for i in I)
                assert member(H.get(tag,q*eye(D)),brute(tab,S,word,q));controls+=1
            assert all(2**len(g)<=q**D for g in groups.values())
            return S,R
        S,R=build(((0,1),(2,3)));ex=any(brute(tab,S,dict(zip(range(4),x)),q)!=(0,) for x in co(range(4)));assert ex==bool(R)
        if R:assert brute(tab,S,R[0][0],q)!=(0,)
        else:zero+=1
        fixtures+=1
print('actual modular-branch fixtures:',fixtures,'all-zero roots:',zero,'branch span checks:',controls,'actual joins:',joins)
