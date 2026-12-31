"""Paid partial-dual projection, no allocation in powered dimension."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3281_C3288/ROOT3287'))
from sumtrain import *
from dual import pair,duals,dot

def separate(z,r,t,dim):
    """Every x matrix zero or a common nonzero term-only state transfer."""
    rows=[z.layers[r][t,x] for x in range(dim)]
    vals={a for a in rows if any(a)}
    if len(vals)>1: raise ValueError('coordinate-dependent transfer')
    return tuple(int(any(a)) for a in rows)

def sparse_duals(cols):
    piv={}; basis=[]; inds=[]
    for i,a in enumerate(cols):
        b=a
        while b:
            p=b.bit_length()-1
            if p in piv:b^=piv[p]
            else:
                piv[p]=b;basis.append(a);inds.append(i);break
    for t,d in zip(inds,duals(basis)):
        if all(dot(d,c)==int(i==t) for i,c in enumerate(cols)):
            yield t,d

def choose(T,d,k,j,tr,r):
    bs=[separate(tr[1],r,t,d[1])for t in range(k)]
    cs=[separate(tr[2],r,t,d[2])for t in range(k)]
    cols=[pair(b,c)for b,c in zip(bs,cs)]
    slices=[]
    width=d[1]*d[2]
    for x in range(d[0]):
        slices.append(sum(int(v)<<i for i,v in enumerate(T[x*width:(x+1)*width])))
    for t,f in sparse_duals(cols):
        x=next((x for x,s in enumerate(slices)if dot(f,s)),None)
        if x is not None:
            y=bs[t].index(1);z=cs[t].index(1)
            return t,(x,y,z)
    raise ValueError('no singleton dual with nonzero base contraction')

def project_terms(T,d,k,j,tr,r0=0):
    if not 0<=r0<j or not all(goodtrain(z,k,n,j)for z,n in zip(tr,d)):
        raise ValueError('invalid data')
    anchors=[None if r==r0 else choose(T,d,k,j,tr,r) for r in range(j)]
    terms=[]
    for t in range(k):
        row=[]
        for h,n in enumerate(d):
            vals=[]
            for x in range(n):
                word=tuple((t,x) if r==r0 else (anchors[r][0],anchors[r][1][h])for r in range(j))
                vals.append(evaluate(tr[h].initial,tr[h].layers,tr[h].final,word))
            row.append(tuple(vals))
        terms.append(tuple(row))
    # No assumption of candidate validity for this API: exact local check.
    if not P.check(T,d,terms,A.mul2):raise ValueError('projection is not a decomposition')
    return terms

def some_projection(T,d,k,j,tr,r0=None):
    for h in range(j) if r0 is None else [r0]:
        try:return project_terms(T,d,k,j,tr,h)
        except ValueError:continue
    raise ValueError('no admissible active layer')

def compact_verify_partial(F,w,growing=True):
    inp=compact_parse(F,growing)
    ws=W.parseframes(W.unmark(w),3)
    if inp is None or ws is None:return False
    T,d,k,j=inp
    tr=[parse_train(u,k,n,j,len(F))for u,n in zip(ws,d)]
    if any(z is None for z in tr):return False
    if full_mismatch(T,d,k,j,tr) is not None:return False
    try:some_projection(T,d,k,j,tr)
    except ValueError:return False
    return True

def compact_sat_down(F,w,growing=True,r0=None):
    raw=W.unmark(F);ws=W.parseframes(W.unmark(w),3)
    if raw is None or ws is None:return ()
    try:
        _,D=A.U.dag(raw);R=A.ST.compile_system(D.eqs)
        j=R.dim[2]-1 if growing else 1
        dat=A.base(raw,j,1);n=dat[4].d[0];k=len(dat[4].terms);d=(n,n,n)
        inp=compact_input(dat[5],j)
        tr=[parse_train(u,k,n,j,len(inp))for u in ws]
        if any(z is None for z in tr):return ()
        terms=some_projection(dat[4].T,d,k,j,tr,r0)
        return A.U.project(raw,W.mark(P.pack(terms)),dat[:6],1)
    except (ValueError,AssertionError,IndexError,TypeError):
        return ()
