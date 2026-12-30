"""Actual nonlinear one-hot boundary with pure local certificate hints."""
from pathlib import Path
base=Path(__file__).resolve().parents[2]
s=(base/'C3033_C3040/G3036/controls.py').read_text()
start=s.index('# Actual recognized affine macro')
end=s.index('def extension_indices()',start)
s=s[:start]+'''# Anchor x_0 + complete minterm decoder. All decoder wires are
# distinct final signed AND outputs, actual declared pure definitions.
sig=[];groups=[]
for i in range(q):
    labels=[]
    for m in range(1<<rank):
        ls=[i*n+j+1 if (m>>j)&1 else -(i*n+j+1) for j in range(rank)]
        labels.append(E.AndAll(ls))
    assert all(v>0 for v in labels)
    groups.append(labels)
    sig.append([i*n+1]+labels)
'''+s[end:]
# Emit the *actual checked* local certificates, excluding all original
# mixed pair selector clauses and every extension from another copy.
start=s.index('pair_indices=[]')
s=s[:start]+'''certs=0;certHints=0;copydefs=[set() for _ in range(q)]
# Classify actual declared support BEFORE mixed extension declarations.
support0={i+1:frozenset((i//n,)) if i<q*n else frozenset() for i in range(nvar)}
ki=len(H)
for row in E.rec:
    if row[0]!='e':ki+=1;continue
    _,z,a,b=row
    u=support0[abs(a)]|support0[abs(b)];support0[z]=u
    assert len(u)==1
    i=next(iter(u));copydefs[i].update(range(ki,ki+3));ki+=3
assert ki==len(E.db)
for i,ls in enumerate(groups):
    for a,b in itertools.combinations(ls,2):
        j=filtered_rup((-a,-b),copydefs[i]);certs+=1;certHints+=len(E.rec[-1][2])
        assert j<len(E.db)
print('actual exclusively pure onehot certificates',certs,'hints',certHints,flush=True)
'''+s[start:]
start=s.index('rank_checks=0')
end=s.index('exec(part,globals())',start)
s=s[:start]+'''rank_checks=0;actual_hulls=[]
def affine_menu(js,fixed):
    # The name is inherited from the old extraction API. Menu is NOT affine:
    # only zero/one labels per verified orthogonal group plus free anchor bits.
    global rank_checks
    if not js:return [()]
    i=next(iter(color[js[0]]));g=set(v-1 for v in groups[i]);idx={v:j for j,v in enumerate(js)}
    assert g<=idx.keys();other=[v for v in js if v not in g]
    assert other==[i*n]
    # Conservative three-valued evaluation of actual pure signed AND
    # declarations in topological order; fixed prefix may force zeros.
    forced=dict(fixed)
    for z,a,b,j in ext:
        if color[z] not in (frozenset(),frozenset((i,))):continue
        a0=None if abs(a)-1 not in forced else forced[abs(a)-1]==(a>0)
        b0=None if abs(b)-1 not in forced else forced[abs(b)-1]==(b>0)
        bit0=False if a0 is False or b0 is False else True if a0 is True and b0 is True else None
        if bit0 is not None:forced[z]=bit0
    vals=[]
    for label in [None]+sorted(g):
        if label is not None and label in forced and not forced[label]:continue
        for b in (False,True):
            rr={v:v==label for v in g}|{i*n:b}
            if any(v in forced and forced[v]!=x for v,x in rr.items()):continue
            vals.append(tuple(rr[v] for v in js))
    assert len(vals)==len(set(vals)) and len(vals)<=2*(len(g)+1)
    # Tiny reference only: evaluate genuine local extension DAG on *all*
    # compatible assignments, including those violating the original F.
    free=[v for v in range(i*n,(i+1)*n) if v not in fixed]
    for bs in itertools.product((False,True),repeat=len(free)):
        rr=fixed|dict(zip(free,bs))
        for z,a,b,j in ext:
            if color[z] in (frozenset(),frozenset((i,))):
                rr[z]=(rr[abs(a)-1]==(a>0)) and (rr[abs(b)-1]==(b>0))
        assert tuple(rr[v] for v in js) in vals;rank_checks+=1
    return vals
'''+s[end:]
s=s.replace('assert all_boundary<=aff.keys()', '''assert all_boundary=={abs(v)-1 for ls in sig for v in ls}
# Each decoder minterm vector occurs; its free affine hull dimension
# is exactly k-1, even though the actual image has k labels.
for i,ls in enumerate(groups):
    found=set()
    for m in range(1<<rank):
        rr={i*n+j:bool((m>>j)&1) for j in range(rank)}|{i*n+rank:False}
        for z,a,b,j in ext:
            if color[z] in (frozenset(),frozenset((i,))):
                rr[z]=(rr[abs(a)-1]==(a>0)) and (rr[abs(b)-1]==(b>0))
        actual=sum(int(rr[v-1])<<k for k,v in enumerate(ls));assert actual==1<<m
        found.add(actual)
    assert len(found)==1<<rank
print('actual decoder image unit basis',1<<rank,'affine dimension',(1<<rank)-1,'all-copy affine hull cube exponent',q*((1<<rank)-1),flush=True)''')
s=s.replace('peak==3*((1<<rank)-1)','peak==3*((1<<rank)+1)')
s=s.replace("'actual affine reference labels',rank_checks","'actual orthogonality reference labels',rank_checks")
s=s.replace('actual affine signature','actual orthogonal signature').replace('all affine boundary','all orthogonal boundary').replace('static affine boundary','static orthogonal boundary')
exec(compile(s,'orthogonal3060','exec'),{'__file__':__file__,'__name__':'__main__'})
