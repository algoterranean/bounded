"""Two-copy guarded-selector exact first derivative; actual native minimal UNSAT."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2537_C2544/R2537'),str(base/'C2009_C2016/G2012')]
import native_prefix as R
import outer as V

def cnf(F,n,r,chain=False):
    m=len(F); groups=[]; rows=[]; N=2*n
    for copy,rep in ((0,r),(1,r*(m+1))):
        for i,c in enumerate(F):
            c=tuple((abs(l)+copy*n)*(1 if l>0 else -1) for l in c)
            for j in range(rep):
                t,s=N+1,N+2;N+=2
                grp=(copy,i,c,t,s,len(rows));groups.append(grp)
                rows.extend([(-t,*c),(-s,t),*[(-s,-l) for l in c]])
    sels=[g[4] for g in groups]
    if chain and len(sels)>3:
        a=list(range(N+1,N+len(sels)-2));N+=len(a)
        rows.append((sels[0],sels[1],a[0]))
        for i in range(1,len(a)):rows.append((-a[i-1],sels[i+1],a[i]))
        rows.append((-a[-1],sels[-2],sels[-1]))
    else:rows.append(tuple(sels))
    return groups,rows,N
def raw(rows):
    return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
def holds(c,a): return any(bool(a[abs(l)])==(l>0) for l in c)
def sat(rows,a): return all(holds(c,a) for c in rows)
def deleted_witness(groups,rows,N,k):
    a={i:0 for i in range(1,N+1)}
    cutoff=groups[-1][5]+2+len(groups[-1][2])
    aux=list(range(groups[-1][4]+1,N+1))
    if k>=cutoff:
        for j,v in enumerate(aux):a[v]=int(j<k-cutoff)
        return a
    g=next(g for g in groups if g[5]<=k<g[5]+2+len(g[2]))
    _,_,c,t,s,b=g;a[s]=1
    j=groups.index(g);q=0 if j<2 else min(j-1,len(groups)-3)
    for i,v in enumerate(aux):a[v]=int(i<q)
    for l in c:a[abs(l)]=int(l<0)
    if k!=b+1:a[t]=1
    if k>=b+2:
        l=c[k-b-2];a[abs(l)]=int(l>0)
    return a
def native_proof(groups,rows,N):
    actual=list(map(frozenset,rows)); rec=[]
    def res(i,j,v):
        a,b=actual[i],actual[j];assert v in a and -v in b
        c=(a-{v})|(b-{-v});rec.append(['s',i,j,v,sorted(c)])
        actual.append(c);return len(actual)-1
    units=[]
    for _,_,c,t,s,b in groups:
        j=res(b+1,b,t)
        for k,l in enumerate(c):j=res(j,b+2+k,l)
        assert actual[j]=={-s};units.append((j,s))
    cutoff=groups[-1][5]+2+len(groups[-1][2]); umap={s:i for i,s in units}
    last=None
    for j0 in range(cutoff,len(rows)):
        j=j0
        for s in rows[j0]:
            if s in umap:j=res(j,umap[s],s)
        if last is not None:
            v=next(iter(actual[last]));j=res(last,j,v)
        last=j
    assert not actual[last]
    j=last
    f=raw(rows);proof=R.encode_proof(rec,j)
    assert R.check_er_native(f,proof)
    assert not R.check_er_native(f,proof[:-1])
    return len(f),len(proof),len(rec)
def literal_derivative(rows,N,e):
    # Exact integer coefficient of z, evaluated by multiplicity of zero
    # factors at z=0. One falsified clause containing positive e is necessary
    # and sufficient (non-taut distinct literals, actual Boolean suffix).
    total=0;rest=[v for v in range(1,N+1) if v!=e]
    for bits in product((0,1),repeat=N-1):
        a={**dict(zip(rest,bits)),e:0}
        fail=[c for c in rows if not holds(c,a)]
        assert fail
        total+=len(fail)==1 and e in fail[0]
    return total
def symbolic(F,n,r,groups,e):
    # Exactly twice coefficient, grouping by satisfied-clause counts of both
    # data copies. Include multiplicity of the single selected block.
    m=len(F);base=2**r;rep=(r,r*(m+1))
    g0=next((g for g in groups if e in g[3:5]),None)
    aux=e>groups[-1][4]
    aff=g0[0] if g0 else (0 if aux else (e-1)//n)
    coeff=defaultdict(int)
    for bits in product((0,1),repeat=2*n):
        a=dict(zip(range(1,2*n+1),bits))
        if g0 is None and not aux and a[e]:continue
        k=[sum(holds(tuple((abs(l)+c*n)*(1 if l>0 else -1) for l in cl),a) for cl in F) for c in (0,1)]
        mult=0
        if aux:mult=2
        elif g0 is not None:
            c=g0[2]
            if e==g0[4]:mult=2 # selector: global z, full guard mass
            elif not holds(c,a):mult=2 # guard: chosen clause false, missing slot factor1
        else:
            for copy,i,c,t,s,start in groups:
                if copy!=aff:continue
                lit=next((l for l in c if abs(l)==e),None)
                if lit is None:continue
                if any(holds((l,),a) for l in c if l!=lit):continue
                mult+=1 if holds(c,a) else 2 # selected t fixed; remove one factor 2 if true
        coeff[k[0]+(m+1)*k[1]]+=mult
    packed=sum(v*base**i for i,v in coeff.items())
    return packed,aff,coeff
def check_small():
    F=[(1,)];n=1;r=1
    groups,rows,N=cnf(F,n,r)
    for e in range(1,N+1):
        d=literal_derivative(rows,N,e)
        d2,aff,coeff=symbolic(F,n,r,groups,e)
        assert 2*d==d2 and d>0
    assert not any(sat(rows,dict(zip(range(1,N+1),bits))) for bits in product((0,1),repeat=N))
    print('exhaustive full-literal derivative checks',N,'suffix assignments',N*2**(N-1))

def check_large():
    F=[(1,2),(-1,2)];n=2;r=12;m=len(F)
    groups,rows,N=cnf(F,n,r,chain=True)
    assert max(map(len,rows))<=3
    fbits,pbits,steps=native_proof(groups,rows,N)
    native=0
    for i in range(len(rows)):
        a=deleted_witness(groups,rows,N,i)
        assert [j for j,c in enumerate(rows) if not holds(c,a)]==[i]
        # independent archived actual raw Val; don't reencode full large
        # formula at every deletion (all actual clause failures already checked)
        if i<8 or i==len(rows)-1:
            w=V.mark(tuple(a[j] for j in range(1,N+1)))
            assert not V.val(raw(rows),w)
            assert V.val(raw(rows[:i]+rows[i+1:]),w)
            native+=2
    expected=sum(sat(F,dict(zip(range(1,n+1),a))) for a in product((0,1),repeat=n))
    for e in range(1,N+1):
        packed,aff,coeff=symbolic(F,n,r,groups,e)
        assert packed>0 and max(coeff.values())<2**r and packed<2**N
        digs=[];v=packed
        for i in range((m+1)**2):digs.append(v%(2**r));v//=2**r
        assert v==0
        num=sum(k for i,k in enumerate(digs) if ((i//(m+1)) if aff==0 else i%(m+1))==m)
        den=sum(digs)
        assert num*2**n==expected*den
    print('large native raw/ER/records',fbits,pbits,steps,'clauses',len(rows),'all essential',len(rows),'native Val checks',native)
    print('arbitrary first variable exact radix extraction',N,'count',expected,'blocks',len(groups),'r',r)
check_small()
def check_chain_small():
    F=[(1,)];n=1;r=2
    groups,rows,N=cnf(F,n,r,chain=True)
    # K=6 V=17; exhaust only representative aux, selector, guard, data.
    for e in (1,groups[0][3],groups[0][4],N):
        d=literal_derivative(rows,N,e)
        d2,_,_=symbolic(F,n,r,groups,e)
        assert d>0 and 2*d==d2
    print('width3 chain exhaustive derivative checks 4, suffix assignments',4*2**(N-1))
check_chain_small();check_large()
