"""Actual quadratic-label mixed ER proof, sparse ANF normalization."""
from pathlib import Path
base=Path(__file__).resolve().parents[2]
s=(base/'C3033_C3040/G3036/controls.py').read_text()
# r nonlinear features x0*x_j, shared hidden t enforces equality.
s=s.replace('for j in range(rank):\n    F.extend([M.cl([(j,False),(rank,True)]),M.cl([(j,True),(rank,False)])])\nn=rank+1;', 'for j in range(rank+1):\n    F.extend([M.cl([(j,False),(rank+1,True)]),M.cl([(j,True),(rank+1,False)])])\nn=rank+2;')
start=s.index('# Actual recognized affine macro')
end=s.index('def extension_indices()',start)
s=s[:start]+'''# All nonzero XOR combinations of distinct nonlinear quadratic
# monomial features. Actual signed AND gate declarations.
def xor(a,b):
    return E.Or(E.And(a,-b),E.And(-a,b))
sig=[];anchors=[]
for i in range(q):
    a=i*n+1
    f={1<<j:E.And(a,i*n+j+2) for j in range(rank)}
    anchors.append(f[1])
    # visible original all-equal relation implies first feature = x0.
    E.rup((-a,f[1]))
    for m in range(1,1<<rank):
        if m in f:continue
        j=m&-m;f[m]=xor(f[j],f[m^j])
    sig.append([f[m] for m in range(1,1<<rank)])
'''+s[end:]
# Filtered sign clauses use original x0, enough to force all features.
# First signature row equals x0 by actual implication (already emitted).
# Eq-sign proof under both signs uses only actual local defs and rows.
start=s.index('rank_checks=0')
end=s.index('exec(part,globals())',start)
s=s[:start]+'''rank_checks=0;hull_extra=0
def anf_literal(l,A):
    z=A[abs(l)-1]
    return z if l>0 else z^{0}
def mul(p,q):
    assert len(p)*len(q)<=100000 # explicit intermediate paid cap
    out=set()
    for a in p:
        for b in q:
            m=a|b
            if m in out:out.remove(m)
            else:out.add(m)
    return out
def af_span(cols,off):
    piv={}
    for a in cols:
        while a:
            j=a.bit_length()-1
            if j in piv:a^=piv[j]
            else:piv[j]=a;break
    vals=[off]
    for a in piv.values():vals += [v^a for v in vals]
    assert len(vals)==len(set(vals))==2**len(piv)
    return set(vals)
def affine_menu(js,fixed):
    global rank_checks,hull_extra
    off=0;columns={};fallback=[]
    for k,v in enumerate(js):
        if v in fixed:
            if fixed[v]:off^=1<<k
            continue
        if v not in anf:
            fallback.append(1<<k);continue
        mon=set()
        for m in anf[v]:
            alive=True;t=m
            for z,b in fixed.items():
                if t>>z&1:
                    if not b:alive=False;break
                    t ^=1<<z
            if alive:
                if t in mon:mon.remove(t)
                else:mon.add(t)
        for m in mon:
            if m==0:off^=1<<k
            else:columns[m]=columns.get(m,0)^(1<<k)
    values=af_span(list(columns.values())+fallback,off)
    menu=[tuple(bool(v>>k&1) for k in range(len(js))) for v in sorted(values)]
    # Reference only, direct actual gate evaluations on all local inputs,
    # compare affine hull span of actual labels, not just witness labels.
    if js:
        i=next(iter(color[js[0]]));free=[v for v in range(i*n,(i+1)*n) if v not in fixed];ref=set()
        for bs in itertools.product((False,True),repeat=len(free)):
            rr=fixed|dict(zip(free,bs))
            for z,a,b,j in ext:
                if color[z] in (frozenset(),frozenset((i,))):
                    rr[z]=(rr[abs(a)-1]==(a>0)) and (rr[abs(b)-1]==(b>0))
            ref.add(sum(int(rr[v])<<k for k,v in enumerate(js)));rank_checks+=1
        v0=next(iter(ref));hull=af_span([v^v0 for v in ref],v0)
        assert ref<=values and hull==values
        hull_extra+=len(values)-len(ref)
    return menu
'''+s[end:]
# Inject exact pure gate ANF verification after prior flattening and color build.
s=s.replace('assert all_boundary<=aff.keys()', '''# Exact sparse Boolean polynomial evaluation from actual gate DAG.
anf={v:{1<<v} for v in range(nvar)}
for z,a,b,j in ext:
    if len(color[z])<=1:
        anf[z]=mul(anf_literal(a,anf),anf_literal(b,anf))
assert all_boundary<=anf.keys()
assert all(max(map(int.bit_count,anf[v]))==2 for v in all_boundary)
print('all boundary forms genuinely nonlinear ANF',len(all_boundary),'max degree',max(m.bit_count() for v in all_boundary for m in anf[v]),flush=True)''')
s=s.replace('order=tuple(range(1,rank))+(0,rank);','order=tuple(range(1,rank+1))+(0,rank+1);')
s=s.replace("'actual affine reference labels',rank_checks","'actual ANF reference assignments',rank_checks,'extra hull labels',hull_extra")
exec(compile(s,'nonlinear3052','exec'),{'__file__':__file__,'__name__':'__main__'})
