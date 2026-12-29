from pathlib import Path
from itertools import product,combinations
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2209_C2216/G2212/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2212)')[0],env)
Q,N,Circuit,identity,apply,comp,tree,residual,parity,valid_edges,rawlabels,exprbits,encode,yes,packet,rand_aff=(
 env[k] for k in ('Q','N','Circuit','identity','apply','comp','tree','residual','parity','valid_edges','rawlabels','bits','encode','yes','packet','rand_aff'))

def solve(m,eq):
    a=[x|b<<m for x,b in eq];j=0;piv=[]
    for i in range(m):
        z=next((k for k in range(j,len(a)) if a[k]>>i&1),None)
        if z is None:continue
        a[j],a[z]=a[z],a[j]
        for k in range(len(a)):
            if k!=j and a[k]>>i&1:a[k]^=a[j]
        piv.append((i,j));j+=1
    if 1<<m in a:return None
    x=sum(((a[k]>>m)&1)<<i for i,k in piv)
    free=[i for i in range(m) if i not in {i for i,k in piv}]
    G=[(1<<z)^sum(((a[k]>>z)&1)<<i for i,k in piv) for z in free]
    return x,G
def XOR(xs):
    z=0
    for x in xs:z^=x
    return z
def status(root,statuses,P):
    vals=[apply(P[i],root) for i in range(len(P))]
    return [parity(a&vals[i])^parity(b&vals[j])^c for i,j,a,b,c in statuses]
def affine_status(m,statuses,P,chart):
    x,G=chart
    b=status(x,statuses,P)
    generators=[[a^z for a,z in zip(status(x^g,statuses,P),b)] for g in G]
    return b,generators
def add(P,Q):return P^Q
def mul(P,Q):
    R=set()
    for a in P:
        for b in Q:
            u=a|b
            if u in R:R.remove(u)
            else:R.add(u)
    return R
def ev(P,x):return sum((a&x)==a for a in P)%2
def status_polys(b,G):
    return [(({0} if c else set()) | {1<<i for i,g in enumerate(G) if g[j]}) for j,c in enumerate(b)]
def indicator(ps,s,d):
    k=1<<(s-1)
    coeff=[{0}]+[set() for _ in range(k)]
    for P in ps:
        for j in range(k,0,-1):
            coeff[j]=add(coeff[j],mul(coeff[j-1],P))
    out={0}
    for j in range(s):
        bit=coeff[1<<j]
        out=mul(out,bit if d>>j&1 else add({0},bit))
    assert all(a.bit_count()<1<<s for a in out)
    return out
def ward_constant(b,G,s):
    for k in range(1,min(s,len(G))+1):
        for I in combinations(range(len(G)),k):
            q=sum((1-2*c)*all(G[i][j] for i in I) for j,c in enumerate(b))
            if q%(1<<(s-k+1)):return False
    return True
rng=random.Random(2217)
stats=dict(charts=0,roots=0,affine_values=0,residue_indicators=0,zero_indicators=0,nonconstant_excluded=0,ward=0)
for m in range(1,7):
    for _ in range(25):
        v=3
        edges=[(i-1,i,rand_aff(m,rng)) for i in range(1,v)]
        root=rng.randrange(1<<m);P,_=tree(m,v,edges)
        if rng.randrange(2):
            i,j=rng.randrange(v),rng.randrange(v)
            A,_=rand_aff(m,rng);z=apply(P[i],root);t=apply(P[j],root)
            h=(A,apply((A,0),z)^t);edges.append((i,j,h))
        P,T,H,eq=residual(m,v,edges);sol=solve(m,eq);assert sol is not None
        x,G=sol
        xs=[x^XOR(g for i,g in enumerate(G) if a>>i&1) for a in range(1<<len(G))]
        truth=[r for r in range(1<<m) if all(parity(z&r)==b for z,b in eq)]
        assert len(xs)==len(set(xs)) and set(xs)==set(truth)
        sts=[(rng.randrange(v),rng.randrange(v),rng.randrange(1<<m),rng.randrange(1<<m),rng.randrange(2)) for _ in range(rng.randrange(1,11))]
        b,B=affine_status(m,sts,P,sol);ps=status_polys(b,B)
        vals=[status(r,sts,P) for r in xs];wt=[sum(vv) for vv in vals]
        for a,vv in enumerate(vals):
            assert [ev(pol,a) for pol in ps]==vv
            stats['affine_values']+=len(ps)
        for s in (1,2,3):
            res={w%(1<<s) for w in wt}
            assert ward_constant(b,B,s)==(len(res)==1)
            stats['ward']+=1
            for d in range(1<<s):
                I=indicator(ps,s,d)
                assert (not I)==(d not in res)
                assert all(ev(I,a)==(w%(1<<s)==d) for a,w in enumerate(wt))
                stats['residue_indicators']+=1
                if not I:
                    stats['zero_indicators']+=1
                    if len(res)>1:stats['nonconstant_excluded']+=1
        stats['charts']+=1;stats['roots']+=len(xs)
print('symbolic affine charts/residue checks',stats)

def add_status_count(m,v,edges,sts,d):
    c=encode(m,v,edges)
    flags=[]
    for i,j,a,b,offset in sts:
        vs=[i*m+t for t in range(m) if a>>t&1]+[j*m+t for t in range(m) if b>>t&1]
        # Shared coordinate duplicated across i=j is allowed; gates retain
        # actual two uses and XOR correctly.
        if not vs:z=c.gate((),lambda:0)
        else:
            z=vs[0]
            for t in vs[1:]:z=c.gate((z,t),lambda x,y:x^y)
        if offset:z=c.gate((z,),lambda x:1-x)
        flags.append(z)
    width=max(1,len(sts).bit_length());zero=c.gate((),lambda:0);reg=[zero]*width
    for f in flags:
        carry=f;new=[]
        for a in reg:
            new.append(c.gate((a,carry),lambda x,y:x^y))
            carry=c.gate((a,carry),lambda x,y:x&y)
        reg=new
    for j,a in enumerate(reg):c.C.append(((a,(d>>j)&1),))
    return c
E,ep=yes()
rawtests=full=negative=0;maxraw=0;status_pairs=0
for nform in (7,6):
    m=3;v=2;edges=[(0,1,identity(m))];P,T,H,eq=residual(m,v,edges)
    sts=[(0,1,1,q^1,0) for q in range(1,nform+1)]
    sol=solve(m,eq);b,G=affine_status(m,sts,P,sol);ps=status_polys(b,G)
    for i,j in combinations(range(nform),2):
        assert {(status(x,sts,P)[i],status(x,sts,P)[j]) for x in range(8)}==set(product((0,1),repeat=2))
        status_pairs+=1
    assert indicator(ps,2,2)==set()
    assert (not ward_constant(b,G,2))==(nform==6)
    # 6 distinct linear forms: residue set {0,3}, nonconstant, parity passes.
    assert indicator(ps,1,0)
    for d in (0,2,3,4):
        c=add_status_count(m,v,edges,sts,d);F=c.raw();maxraw=max(maxraw,len(F));good=0;rec=None
        for labels in product(range(1<<m),repeat=v):
            z=c.assignment(rawlabels(m,labels))
            ok=valid_edges(edges,labels) and sum(status(labels[0],sts,P))==d
            assert N.raw_verify(F,z)==ok
            rawtests+=1
            if ok:
                good+=1
                if rec is None:rec=packet(E,ep,F,z);full+=1
        if d==2:assert good==0;negative+=1
        print('actual status forms/target/root solutions',nform,d,good,'raw bits',len(F))
print('actual marked raw tests',rawtests,'positive full Q',full,'negative certified instances',negative,'all pair-status checks',status_pairs,'max raw bits',maxraw)
# Counter-wire chain each status determines a unique prefix state; final
# weight square selects count exactly, over integers and modulo every p^s.
controls=0
for e in range(1,9):
    for b in product((0,1),repeat=e):
        c=[0]
        for z in b:c.append(c[-1]+z)
        for d in range(e+1):
            assert ((c[-1]-d)**2==0)==(sum(b)==d)
            controls+=1
print('counter wire level controls',controls)
# Actual status-weight polynomials from the same identity affine networks:
# recover their genuine selected-level count tensor power in extension
# rings; count zero mod p^s is explicitly NOT the residue-exclusion test.
p=C/'C2193_C2200/ROOT2199/control.py';env2={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2199)')[0],env2)
Ring=env2['Ring']
def powr(R,a,n):
    z=R.o
    while n:
        if n&1:z=R.mul(z,a)
        a=R.mul(a,a);n//=2
    return z
cc=alias=0
for nform in (6,7):
    P,_=tree(3,2,[(0,1,identity(3))])
    sts=[(0,1,1,q^1,0) for q in range(1,nform+1)]
    wt=[sum(status(x,sts,P)) for x in range(8)]
    for d in (2,3,4):
        count=wt.count(d);deg=max((z-d)**2 for z in wt)
        for p in (2,3):
            for s in (1,2):
                for r in (1,2):
                    # Actual support degree; the broader q²r bound is safe.
                    D=deg*r;R=Ring(p,s,D)
                    nodes=R.nodes(D)
                    total=R.z
                    for j,t in enumerate(nodes):
                        num=den=R.o
                        for i,v in enumerate(nodes):
                            if i!=j:
                                num=R.mul(num,R.neg(v));den=R.mul(den,R.sub(t,v))
                        y=R.z
                        for z in wt:y=R.add(y,powr(R,t,(z-d)**2))
                        total=R.add(total,R.mul(R.mul(num,R.inv(den)),powr(R,y,r)))
                    assert total==R.c(count**r)
                    if count and total==R.z:alias+=1
                    cc+=1
print('actual count-wire polynomial powers',cc,'positive support scalar modular aliases',alias)
