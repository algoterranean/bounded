"""Actual gate-atom affine frontier, dense hidden Boolean ANF."""
from pathlib import Path
base=Path(__file__).resolve().parents[2]
s=(base/'C3033_C3040/G3036/controls.py').read_text()
s=s.replace('F=[]\nfor j in range(rank):\n    F.extend([M.cl([(j,False),(rank,True)]),M.cl([(j,True),(rank,False)])])\nn=rank+1;', 'dense=4; nv0=2*dense+rank; F=[]\nfor j in range(nv0):\n    F.extend([M.cl([(j,False),(nv0,True)]),M.cl([(j,True),(nv0,False)])])\nn=nv0+1;')
start=s.index('# Actual recognized affine macro')
end=s.index('def extension_indices()',start)
s=s[:start]+'''# Dense core ∏ (x OR y) has exactly 3^dense ANF monomials.
# Each nonlinear seed multiplies by a different extra original input.
def xor(a,b):return E.Or(E.And(a,-b),E.And(-a,b))
sig=[];seeds=[]
for i in range(q):
    ls=[E.Or(i*n+2*j+1,i*n+2*j+2) for j in range(dense)]
    core=E.AndAll(ls)
    f={1<<j:E.And(core,i*n+2*dense+j+1) for j in range(rank)}
    seeds.append([f[1<<j] for j in range(rank)])
    a=i*n+1
    E.rup((-a,f[1]));E.rup((a,-f[1]))
    for m in range(1,1<<rank):
        if m in f:continue
        j=m&-m;f[m]=xor(f[j],f[m^j])
    sig.append([f[m] for m in range(1,1<<rank)])
'''+s[end:]
# Proof-certified local equality constraints. Each hint set restricted
# to original copy F plus pure definitions of that copy.
cut=s.index('pair_indices=[]')
s=s[:cut]+"""quotient='quotient' in sys.argv
local_eq=[[] for _ in range(q)]; local_checks=0
if quotient:
    support0={i+1:frozenset((i//n,)) if i<q*n else frozenset() for i in range(nvar)}
    copydefs=[set() for _ in range(q)];ki=len(H)
    for row in E.rec:
        if row[0]!='e':ki+=1;continue
        _,z,a,b=row;u=support0[abs(a)]|support0[abs(b)];support0[z]=u
        if len(u)==1:copydefs[next(iter(u))].update(range(ki,ki+3))
        ki+=3
    assert ki==len(E.db)
    for i,ss in enumerate(seeds):
        allowed=copydefs[i]|set(range(i*len(F),(i+1)*len(F)))
        for v in ss[1:]:
            a,b=ss[0],v
            filtered_rup((-a,b),allowed);filtered_rup((a,-b),allowed)
            local_eq[i].append((a-1,b-1));local_checks+=2
print('explicit pure boundary equality hints',local_checks,'quotient mode',quotient,flush=True)
"""+s[cut:]
start=s.index('rank_checks=0')
end=s.index('exec(part,globals())',start)
s=s[:start]+'''rank_checks=0;refchecks=0;maxrank=0;maxatoms=0
def atom_forms(i,fixed):
    # Form (GF2 coefficient mask,constant). Fresh nonlinear roots are
    # independent *formal* atoms; correlation never assumed.
    defs={z:(a,b) for z,a,b,_ in ext}
    form={v:(0,bool(fixed[v])) if v in fixed else (1<<v,False) for v in range(nvar)}
    def L(l):
        m,b=form[abs(l)-1];return m,b^(l<0)
    def X(a,b):return a[0]^b[0],a[1]^b[1]
    for z,a,b,j in ext:
        if color[z] not in (frozenset(),frozenset((i,))):continue
        p,r=L(a),L(b)
        if p==(0,False) or r==(0,False):out=(0,False)
        elif p==(0,True):out=r
        elif r==(0,True):out=p
        elif p==r:out=p
        elif p==(r[0],not r[1]):out=(0,False)
        elif a<0 and b<0 and -a-1 in defs and -b-1 in defs:
            x,y=defs[-a-1];xx,yy=defs[-b-1]
            # z=¬(x∧y) ∧ ¬(¬x∧¬y) = x XOR y.
            if {xx,yy}=={-x,-y}:out=X(L(x),L(y))
            else:out=(1<<z,False)
        else:out=(1<<z,False)
        form[z]=out
    return form
def affine_menu(js,fixed):
    global rank_checks,refchecks,maxrank,maxatoms
    if not js:return [()]
    i=next(iter(color[js[0]]));forms=atom_forms(i,fixed)
    cols={};off=0
    for k,v in enumerate(js):
        m,b=forms[v]
        if b:off^=1<<k
        while m:
            l=m&-m;m^=l;z=l.bit_length()-1
            cols[z]=cols.get(z,0)^(1<<k)
    piv={}
    for a in cols.values():
        while a:
            j=a.bit_length()-1
            if j in piv:a^=piv[j]
            else:piv[j]=a;break
    basis=list(piv.values()); pre_rank=len(basis)
    # exact intersection with each independently checked local equality
    # row on boundary bits; basis update solves one affine equation.
    ind={v:k for k,v in enumerate(js)}
    for a,b in local_eq[i]:
        eq=(1<<ind[a])^(1<<ind[b])
        odd=lambda x:(x&eq).bit_count()%2
        k=next((j for j,x in enumerate(basis) if odd(x)),None)
        if k is None:
            if odd(off):return []
            continue
        p=basis.pop(k)
        if odd(off):off^=p
        basis=[x^p if odd(x) else x for x in basis]
    vals=[off]
    for a in basis:vals += [v^a for v in vals]
    assert len(vals)==len(set(vals))==2**len(basis)
    maxrank=max(maxrank,len(basis));maxatoms=max(maxatoms,len(cols));rank_checks+=1
    # Independent deterministic actual gate trace samples (not algorithm).
    free=[v for v in range(i*n,(i+1)*n) if v not in fixed]
    for t in range(min(32,1<<len(free))):
        # spread over true, false and varying assignments
        bs=[bool(((t*0x9e3779b1)>>(j%32))&1) for j in range(len(free))]
        rr=fixed|dict(zip(free,bs))
        for z,a,b,j in ext:
            if color[z] in (frozenset(),frozenset((i,))):
                rr[z]=(rr[abs(a)-1]==(a>0)) and (rr[abs(b)-1]==(b>0))
        actual=sum(int(rr[v])<<k for k,v in enumerate(js))
        good=all(any(rr[i*n+v]==b for v,b in c) for c in F)
        if (not quotient) or good:assert actual in vals
        # Stronger: substitute actual values of every formal atom.
        for v in js:
            m,b=forms[v]
            while m:
                w=m&-m;m^=w;b^=rr[w.bit_length()-1]
            assert b==rr[v]
        refchecks+=1
    return [tuple(bool(v>>k&1) for k in range(len(js))) for v in sorted(vals)]
'''+s[end:]
s=s.replace('assert all_boundary<=aff.keys()', '''# Independently expand the tiny fixture to measure where the old
# explicitly charged ANF cap would fail. NOT used by menu algorithm.
def amul(p,q):
    out=set()
    for a in p:
        for b in q:
            m=a|b
            if m in out:out.remove(m)
            else:out.add(m)
    return out
A={v:{1<<v} for v in range(nvar)}
def AL(l):return A[abs(l)-1] if l>0 else A[abs(l)-1]^{0}
for z,a,b,j in ext:
    if len(color[z])<=1:A[z]=amul(AL(a),AL(b))
assert all_boundary<=A.keys() and all(len(A[v])>=3**dense for v in all_boundary)
assert all(len(A[v-1])==3**dense for ss in seeds for v in ss)
print('hidden ANF boundary min/max',min(len(A[v]) for v in all_boundary),max(len(A[v]) for v in all_boundary),'old charged cap',64,flush=True)
for i in range(q):
    fs=atom_forms(i,{s:False for s in slots.values()})
    labels={z for v in all_boundary if color[v]==frozenset((i,)) for z in range(len(HH)+nvar) if fs[v][0]>>z&1}
    assert len(labels)<=rank
print('unrestricted boundary formal rank at most',rank,'each copy',flush=True)''')
s=s.replace('order=tuple(range(1,rank))+(0,rank);','order=tuple(range(2*dense,nv0))+tuple(range(2*dense))+(nv0,);')
s=s.replace("'actual affine reference labels',rank_checks","'actual gate-atom menu checks',rank_checks,'direct reference',refchecks,'maxrank',maxrank,'max formal active atoms',maxatoms")
s=s.replace('actual affine signature','actual gate-atom signature').replace('all affine boundary','all gate-atom boundary').replace('static affine boundary','static gate-atom boundary')
exec(compile(s,'linearization3076','exec'),{'__file__':__file__,'__name__':'__main__'})
