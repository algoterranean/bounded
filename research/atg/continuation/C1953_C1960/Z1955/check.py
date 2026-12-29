"""Exact affine-form matroid cut count/actual witness for genuine raw F.
No #SAT oracle in solver; exhaustive only finite independent audit.
"""
from pathlib import Path
import importlib.util,sys,itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1921_C1928/Z1923/check.py'
ns={'__file__':str(p),'__name__':'z1923_matroid_support'}
exec(p.read_text().split('for n in (6,8,12,20,32,48):fixture')[0],ns)
a=ns['a'];extract=ns['extract'];affine=ns['affine'];rng=random.Random(1955)
S=dict(fixtures=0,rawbits=0,positive=0,negative=0,counts_checked=0,
       leaf_profiles=0,child_pairs=0,interface_max=0,dense_support=0,
       raw_variables=0,seed_variables=0,actual_lifts=0,stream_caps=0,
       arbitrary_cases=0,wide_clause_rank=0)
def dot(x,y):return (x&y).bit_count()&1
def basis(xs):
    B={}
    for x in xs:
        while x:
            k=x.bit_length()-1
            if k in B:x^=B[k]
            else:B[k]=x;break
    return tuple(B[k] for k in sorted(B))
def repr_in(B,x):
    z=0
    for j in reversed(range(len(B))):
        u=B[j]
        if x>>(u.bit_length()-1)&1:x^=u;z|=1<<j
    assert x==0
    return z
def lin(B,z):
    x=0
    for j,u in enumerate(B):
        if z>>j&1:x^=u
    return x
def null(rows,n):
    A=[[(x>>j)&1 for j in range(n)] for x in rows]
    _,K=affine(A,[0]*len(A),n,2)
    return tuple(sum(b<<j for j,b in enumerate(v)) for v in K)
def intersection(A,B,g):
    # Orthogonal complement of sum of complements.
    return basis(null(null(A,g)+null(B,g),g))
def value(B,alpha,u):return dot(alpha,repr_in(B,u))
def make(F):
    vs,systems=extract(F,(2,))
    if systems is None:return None
    H,b=systems[2];res=affine(H,b,len(vs),2)
    if res is None:return None
    o,K=res;g=len(K);loc={v:j for j,v in enumerate(vs)}
    forms=[sum(v[j]<<i for i,v in enumerate(K)) for j in range(len(vs))]
    C=[]
    for cl in a.parse(F):
        # Literal satisfied iff affine form equals actual polarity xor origin.
        C.append(tuple((forms[loc[v]],s^o[loc[v]]) for v,s in cl))
    return vs,o,K,g,C,forms
def tree(ids,balanced=True):
    if len(ids)==1:return ids,None,None
    j=len(ids)//2 if balanced else len(ids)-1
    return ids,tree(ids[:j],balanced),tree(ids[j:],balanced)
def solve(F,desc,balanced=True):
    vs,o,K,g,C,forms=desc
    # An actual clause C is false iff its functional takes indicated
    # opposite literals for all its forms. Its forms span local U_C.
    U=[basis(v for v,b in cl) for cl in C];allU=basis(v for V in U for v in V)
    if not C:
        return 1<<g,a.mark((0,)*a.width(a.parse(F)))
    T=tree(tuple(range(len(C))),balanced)
    def node(t):
        ids,L,R=t;V=basis(v for i in ids for v in U[i])
        O=basis(v for i in range(len(C)) if i not in ids for v in U[i])
        I=intersection(V,O,g);lam=len(I);S['interface_max']=max(S['interface_max'],lam)
        D={}
        if not L:
            i=ids[0];local=U[i];assert local==V
            # Unknown local functional beta evaluated on the local basis.
            E=[repr_in(V,u) for u,b in C[i]]
            rr=affine([[(z>>j)&1 for j in range(len(V))] for z in E],[b^1 for u,b in C[i]],len(V),2)
            bad=None if rr is None else sum(v<<j for j,v in enumerate(rr[0]))
            if rr is not None:assert not rr[1]
            Ap=[repr_in(V,u) for u in I]
            for alpha in range(1<<lam):
                eq=[[(z>>j)&1 for j in range(len(V))] for z in Ap]
                w,K0=affine(eq,[(alpha>>j)&1 for j in range(lam)],len(V),2)
                beta=sum(v<<j for j,v in enumerate(w))
                badhere=bad is not None and all(dot(bad,q)==((alpha>>j)&1) for j,q in enumerate(Ap))
                cnt=(1<<len(K0))-int(badhere)
                if cnt:
                    if beta==bad:
                        assert K0;beta^=sum(v<<j for j,v in enumerate(K0[0]))
                    assert beta!=bad and any(value(V,beta,u)==b for u,b in C[i])
                    # genuine chosen local functional on V; no fake labels.
                    D[alpha]=(cnt,beta)
                S['leaf_profiles']+=1
            return V,I,D
        VA,IA,DA=node(L);VB,IB,DB=node(R)
        J=intersection(VA,VB,g)
        # Each parent boundary vector decomposes as a+b with a∈IA,b∈IB.
        AB=basis(IA+IB);assert all(repr_in(AB,u)>=0 for u in I)
        # Use Gaussian to get one concrete decomposition even with overlap.
        decomp=[]
        for u in I:
            cols=IA+IB;eq=[[(v>>j)&1 for v in cols] for j in range(g)]
            x,_=affine(eq,[(u>>j)&1 for j in range(g)],len(cols),2)
            za=sum(b<<j for j,b in enumerate(x[:len(IA)]))
            zb=sum(b<<j for j,b in enumerate(x[len(IA):]))
            assert lin(IA,za)^lin(IB,zb)==u;decomp.append((za,zb))
        # For witness glue, a local functional is represented on V's basis.
        # Recover its values from child chosen full functional restrictions.
        Ccols=VA+VB
        vdec=[]
        for u in V:
            eq=[[(v>>j)&1 for v in Ccols] for j in range(g)]
            x,_=affine(eq,[(u>>j)&1 for j in range(g)],len(Ccols),2)
            vdec.append((sum(b<<j for j,b in enumerate(x[:len(VA)])),sum(b<<j for j,b in enumerate(x[len(VA):]))))
        for alpha,(ca,wa) in DA.items():
            for beta,(cb,wb) in DB.items():
                if any(value(IA,alpha,u)!=value(IB,beta,u) for u in J):continue
                key=sum((dot(alpha,x)^dot(beta,y))<<i for i,(x,y) in enumerate(decomp))
                assert key<1<<lam
                rep=sum((dot(wa,x)^dot(wb,y))<<i for i,(x,y) in enumerate(vdec))
                if key in D:D[key]=(D[key][0]+ca*cb,D[key][1])
                else:D[key]=(ca*cb,rep)
                S['child_pairs']+=1
        return V,I,D
    V,I,D=node(T);assert not I and V==allU
    if not D:return 0,None
    cnt,u=D[0]
    # At root choose a real seed functional extending chosen dual word.
    eq=[[(v>>j)&1 for j in range(g)] for v in V]
    x,K0=affine(eq,[(u>>j)&1 for j in range(len(V))],g,2)
    seed=sum(b<<j for j,b in enumerate(x))
    raw=[0]*a.width(a.parse(F))
    for i,v in enumerate(vs):raw[v]=o[i]^dot(forms[i],seed)
    W=a.mark(raw);assert a.verify(F,W)
    S['actual_lifts']+=1
    return cnt*(1<<len(K0)),W
def audit(F,expect=None):
    desc=make(F);S['fixtures']+=1;S['rawbits']+=len(F)
    if expect is None:
        n=a.width(a.parse(F));vs=sorted({i for cl in a.parse(F) for i,b in cl});expect=0
        for b in itertools.product((0,1),repeat=len(vs)):
            w=[0]*n
            for i,z in zip(vs,b):w[i]=z
            expect+=int(a.verify(F,a.mark(w)))
    if desc is None:
        assert expect==0;S['negative']+=1;return
    S['raw_variables']+=len(desc[0]);S['seed_variables']+=desc[3]
    for bal in (True,False):
        c,w=solve(F,desc,bal);assert c==expect and bool(w)==bool(expect)
        S['counts_checked']+=1
    if expect:S['positive']+=1
    else:S['negative']+=1
def cl(ids,ok):
    return tuple(tuple((i,1-b) for i,b in zip(ids,x)) for x in itertools.product((0,1),repeat=len(ids)) if not ok(x))
for _ in range(70):
    n=rng.randrange(1,6);C=[]
    for j in range(rng.randrange(1,8)):
        V=rng.sample(range(n),rng.randrange(1,min(4,n)+1));C.append(tuple((i,rng.randrange(2)) for i in V))
    C.extend(((i,0),(i,1)) for i in range(n))
    audit(a.encode(tuple(C)));S['arbitrary_cases']+=1
# Actual linear trace in original clause order: prefix parity r_i of seeds.
# Local clauses read dense global forms but only live previous state passes
# to future, plus as-yet-unread independent seeds. Avoid taut source gates
# at end (they would make all variables live); actual complete parity groups.
for n in (4,6,9,12):
    seeds=[2*i for i in range(n)];r=[2*i+1 for i in range(n)]
    C=list(cl((seeds[0],r[0]),lambda x:x[0]==x[1]))
    for i in range(1,n):
        C.extend(cl((r[i-1],seeds[i],r[i]),lambda x:sum(x)%2==0))
        C.append(((r[i],1),(seeds[i],1)))
    F=a.encode(tuple(C));cnt=0
    for z in itertools.product((0,1),repeat=n):
        w=[0]*(2*n);pr=0
        for i,b in enumerate(z):w[seeds[i]]=b;pr^=b;w[r[i]]=pr
        cnt+=int(a.verify(F,a.mark(w)))
    desc=make(F);assert desc is not None
    S['dense_support']=max(S['dense_support'],max(x.bit_count() for x in desc[-1]))
    # Verify every original raw clause-prefix cut has λ≤2, independent
    # of dense parity support. Balanced tree across intervals may add one.
    U=[basis(v for v,b in c) for c in desc[4]]
    for i in range(1,len(U)):
        x=basis(v for q in U[:i] for v in q);y=basis(v for q in U[i:] for v in q)
        assert len(intersection(x,y,desc[3]))<=2;S['stream_caps']+=1
    audit(F,cnt)
# Single huge clause: rank large, but leaf boundary small and exact count
# direct by subtracting one forbidden functional, no 2^rank enumeration.
for n in (10,20,40):
    F=a.encode((tuple((i,1) for i in range(n)),))
    desc=make(F);assert desc is not None and desc[3]==n
    S['wide_clause_rank']=max(S['wide_clause_rank'],len(basis(v for v,b in desc[4][0])))
    audit(F,(1<<n)-1)

# Prime-power dual-module controls use exact finite span/function enumeration
# as oracle, not the production local-ring diagonalization algorithm.
S.update(ring_fixtures=0,ring_counts=0,ring_boolean_checks=0,ring_leaf_formula=0,
         ring_glues=0,ring_extension_checks=0,valuation_savings=0)
def ringfixture(q,p,typ):
    g=3;params=list(itertools.product(range(q),repeat=g));zero=(0,)*g
    add=lambda u,v:tuple((x+y)%q for x,y in zip(u,v))
    mul=lambda j,u:tuple(j*x%q for x in u)
    val=lambda u,c:sum(x*y for x,y in zip(u,c))%q
    if typ=='sum':
        coeff=[(1,0,0),(0,1,0),((-1)%q,(-1)%q,p)]
        C=list(cl((0,1,2),lambda x:(q//p)*sum(x)%q==0))
        C.extend([((0,1),(1,1),(2,1)),((0,0),(1,1))])
        validR=lambda x:(q//p)*sum(x)%q==0
    else:
        coeff=[(p,0,0),(0,1,0),(0,0,1)]
        C=list(cl((0,),lambda x:(q//p)*x[0]%q==0))
        C.extend([((0,0),(1,1)),((0,0),(2,1))])
        validR=lambda x:(q//p)*x[0]%q==0
    coeff=[tuple(x%q for x in u) for u in coeff];F=a.encode(tuple(C));images={tuple(val(u,c) for u in coeff) for c in params}
    assert images=={x for x in itertools.product(range(q),repeat=3) if validR(x)}
    # ring envelope covers all genuine Boolean words. Enforce Boolean
    # validity as separate actual arithmetic factors, not just field SAT.
    factors=[('cl',tuple((coeff[i],b) for i,b in c)) for c in C]
    factors += [('bool',((u,0),)) for u in coeff]
    def span(V):
        S0={zero}
        for v in V:S0={add(x,mul(i,v)) for x in S0 for i in range(q)}
        return tuple(sorted(S0))
    U=[span(u for u,b in c) for kind,c in factors]
    cache={}
    def funcs(U):
        if U not in cache:
            cache[U]={tuple(val(u,c) for u in U) for c in params}
            assert len(cache[U])==len(U)
        return cache[U]
    def restrict(U,s,I):d=dict(zip(U,s));return tuple(d[x] for x in I)
    def node(ids):
        V=span(v for i in ids for v in U[i]);O=span(v for i in range(len(factors)) if i not in ids for v in U[i]);I=tuple(sorted(set(V)&set(O)))
        vf=funcs(V);ifi=funcs(I);assert len(vf)==len(V) and len(ifi)==len(I)
        # Finite check of dual restriction surjectivity and equal fibers.
        for alpha in ifi:
            assert sum(restrict(V,x,I)==alpha for x in vf)==len(V)//len(I)
            S['ring_extension_checks']+=1
        D={}
        if len(ids)==1:
            i=ids[0];kind,c=factors[i]
            for alpha in ifi:
                ff=[s for s in vf if restrict(V,s,I)==alpha]
                def okay(s):
                    d=dict(zip(V,s))
                    if kind=='bool':return d[c[0][0]] in (0,1)
                    return any(d[u]==b for u,b in c)
                good=[s for s in ff if okay(s)]
                if kind=='cl':
                    assert len(good)==len(V)//len(I)-int(any(not okay(s) for s in ff))
                    assert sum(not okay(s) for s in ff)<=1
                else:assert len(good)<=2;S['ring_boolean_checks']+=1
                if good:D[alpha]=(len(good),good[0])
                S['ring_leaf_formula']+=1
            return V,I,D
        h=len(ids)//2;A,IA,DA=node(ids[:h]);B,IB,DB=node(ids[h:]);J=set(A)&set(B)
        choose={}
        for x in A:
            for y in B:choose.setdefault(add(x,y),(x,y))
        assert set(choose)==set(V)
        for alpha,(n,wa) in DA.items():
            aa=dict(zip(IA,alpha));fa=dict(zip(A,wa))
            for beta,(m,wb) in DB.items():
                bb=dict(zip(IB,beta));fb=dict(zip(B,wb))
                if any(aa[j]!=bb[j] for j in J):continue
                z=tuple((fa[choose[u][0]]+fb[choose[u][1]])%q for u in V)
                assert z in vf
                k=restrict(V,z,I)
                if k in D:D[k]=(D[k][0]+n*m,D[k][1])
                else:D[k]=(n*m,z)
                S['ring_glues']+=1
        return V,I,D
    V,I,D=node(tuple(range(len(factors))))
    assert I==(zero,)
    rawcount=sum(a.verify(F,a.mark(x)) for x in itertools.product((0,1),repeat=3))
    ker=len(params)//len(images)
    if not D:assert rawcount==0
    else:
        n,w=D[(0,)];assert n*len(params)//len(V)//ker==rawcount
        c=next(c for c in params if tuple(val(u,c) for u in V)==w)
        x=tuple(val(u,c) for u in coeff);assert a.verify(F,a.mark(x))
    # A coordinate of form p e1 spans q/p values, not q, giving genuine
    # valuation saving on the dual interface if shared by two factors.
    if typ=='torsion':
        V=span([coeff[0]]);assert len(V)==q//p and len(funcs(V))==q//p
        S['valuation_savings']+=1
    S['ring_counts']+=1;S['ring_fixtures']+=1
for q,p in ((4,2),(3,3)):
    for ty in ('sum','torsion'):ringfixture(q,p,ty)
print(S)
