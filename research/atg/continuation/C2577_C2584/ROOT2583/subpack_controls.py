"""Actual marked raw combined receipts, including deliberately unsafe
toy negative branch to test the exact conflict transport."""
from controls import *
def info(L,mask):
    rows=[i for i in range(len(L)) if not mask[i]]
    offs=[]
    if len(rows)>1:
        n=len(rows)
        for i in rows:offs.append(n);n+=width(L[i])
    elif len(rows)==1:offs=[0]
    return residual(L,mask),rows,offs
def project(L,mask,w):
    F,rows,offs=info(L,mask)
    assert F is not None and val(F,w)
    if len(rows)==1:return rows[0],w
    j=next(k for k in range(len(rows)) if w[k])
    i=rows[j];out=w[offs[j]:offs[j]+width(L[i])]
    assert val(L[i],out)
    return i,out
def lift(L,mask,i,w):
    F,rows,offs=info(L,mask)
    assert F is not None and i in rows and val(L[i],w)
    if len(rows)==1:return w
    j=rows.index(i);a=[0]*width(F);a[j]=1
    a[offs[j]:offs[j]+len(w)]=w
    assert val(F,a)
    return tuple(a)
packchecks=aggregates=projections=lifts=0
for L in product(forms,repeat=3):
    actual=tuple(truth(f) for f in L)
    for force in range(-1,3): # -1 genuine safe; else deliberately suppress one positive
        packs=[]
        for inds in ((0,1),(1,2),(0,2)):
            sub=tuple(L[i] for i in inds)
            mask=tuple(actual[i] and i!=force for i in inds)
            found=[]
            for F,yes in zip(sub,mask):
                w=next((w for w in product((0,1),repeat=width(F)) if val(F,w)),None) if yes else None
                if yes:assert w is not None
                found.append(w)
            R=residual(sub,mask)
            c=None if R is None else enc(R)
            # This toy uses literal receipt equality. For force=-1 receipt is
            # actually standard-sound; force≥0 tests conflict route.
            if R is not None and force==-1:assert not truth(R)
            packs.append((inds,sub,mask,found,c))
            packchecks+=1
        marked=tuple(any(i in inds and mask[inds.index(i)] for inds,sub,mask,w,c in packs) for i in range(3))
        assert marked==tuple(a and i!=force for i,a in enumerate(actual))
        for i,b in enumerate(marked):
            if b:
                assert any(i in inds and mask[inds.index(i)] and val(L[i],w[inds.index(i)]) for inds,sub,mask,w,c in packs)
            else:assert any(i in inds and not mask[inds.index(i)] and c is not None for inds,sub,mask,w,c in packs)
        aggregates+=1
        R=residual(L,marked)
        if R is None:continue
        if force==-1:assert not truth(R)
        for w in product((0,1),repeat=width(R)):
            if not val(R,w):continue
            i,a=project(L,marked,w);projections+=1
            inds,sub,mask,_,c=next(p for p in packs if i in p[0] and not p[2][p[0].index(i)])
            b=lift(sub,mask,inds.index(i),a)
            assert val(residual(sub,mask),b) and c==enc(residual(sub,mask));lifts+=1
print('literal local complete pack checks',packchecks)
print('positive-priority aggregates',aggregates)
print('deliberate old receipt conflict projections',projections)
print('exact old residual witness lifts',lifts)
