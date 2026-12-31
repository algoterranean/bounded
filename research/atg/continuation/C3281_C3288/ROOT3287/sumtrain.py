"""Exact ALL-leg layered matrix-product CP verification over GF2.
Term-digit sums and Kronecker products contract each layer, then span test.
No explicit powered tensor or CP ever allocated.
"""
from pathlib import Path
from itertools import product
from dataclasses import dataclass
import sys
RDIR=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(RDIR/'C3273_C3280/ROOT3279'))
from span3279 import step,basis_add,evaluate
from dual import A,P
sys.path.insert(0,str(RDIR/'C3265_C3272/ROOT3271'))
from paid_power import structural
W=A.W
@dataclass
class Train:
    widths:tuple
    initial:int
    final:int
    layers:list

def ones(v):
    while v:
        x=v&-v;yield x.bit_length()-1;v^=x

def kronvec(x,y,r):
    ans=0
    for i in ones(x):ans|=y<<(i*r)
    return ans

def kron3(x,y,z,ry,rz):
    return kronvec(kronvec(x,y,ry),z,rz)

def tensor_rows(a,b,c,wb,wc):
    return tuple(kron3(x,y,z,wb,wc)for x in a for y in b for z in c)

def scalar_train(terms,axis,j):
    dim=len(terms[0][axis]);k=len(terms)
    layer={(t,x):(terms[t][axis][x],)for t in range(k)for x in range(dim)}
    return Train((1,)*(j+1),1,1,[layer]*j)

def goodtrain(z,k,d,j,maxwidth=None):
    if len(z.widths)!=j+1 or len(z.layers)!=j:return False
    if any(type(w)is not int or w<1 or (maxwidth is not None and w>maxwidth) for w in z.widths):return False
    if any(type(v)is not int or v<0 or v.bit_length()>w for v,w in ((z.initial,z.widths[0]),(z.final,z.widths[-1]))):return False
    for r,layer in enumerate(z.layers):
        if len(layer)!=k*d:return False
        for t in range(k):
            for x in range(d):
                mat=layer.get((t,x))
                if mat is None or len(mat)!=z.widths[r] or any(type(v)is not int or v<0 or v.bit_length()>z.widths[r+1] for v in mat):return False
    return True

def nzletters(z,r,t,d):
    return [(x,z.layers[r][t,x])for x in range(d)if any(z.layers[r][t,x])]

def full_mismatch(T,d,k,j,trains):
    """Return literal output digit word with nonzero residual, or None.
    Rectangular bases allowed. Malformed data raises ValueError.
    """
    if j<1 or k<1 or len(T)!=d[0]*d[1]*d[2] or any(x<1 for x in d) or any(b not in (0,1)for b in T) or len(trains)!=3:
        raise ValueError('invalid base')
    if not all(goodtrain(z,k,x,j) for z,x in zip(trains,d)):raise ValueError('malformed train')
    A1,A2,A3=trains
    widths=[A1.widths[r]*A2.widths[r]*A3.widths[r] for r in range(j+1)]
    init=kron3(A1.initial,A2.initial,A3.initial,A2.widths[0],A3.widths[0])|(1<<widths[0])
    fin=kron3(A1.final,A2.final,A3.final,A2.widths[-1],A3.widths[-1])|(1<<widths[-1])
    base_support={ (x,y,z) for x,y,z,v in P.nz(T,d) if v}
    prev=[(init,())]
    for r in range(j):
        # Sparse local transfer table. Missing letters have all-zero matrix.
        accum={}
        for t in range(k):
            for a,b,c in product(nzletters(A1,r,t,d[0]),nzletters(A2,r,t,d[1]),nzletters(A3,r,t,d[2])):
                key=(a[0],b[0],c[0]);mat=tensor_rows(a[1],b[1],c[1],A2.widths[r+1],A3.widths[r+1])
                old=accum.get(key)
                accum[key]=mat if old is None else tuple(x^y for x,y in zip(old,mat))
        piv={};nxt=[]
        for key in sorted(set(accum)|base_support):
            mat=accum.get(key,(0,)*widths[r])+(int(key in base_support)<<widths[r+1],)
            if not any(mat):continue
            for row,pre in prev:
                v=step(row,mat)
                if basis_add(piv,v):nxt.append((v,pre+(key,)))
        prev=nxt
        if not prev:return None
    return next((pre for row,pre in prev if (row&fin).bit_count()&1),None)

def word_entry(T,d,k,j,trains,word):
    # Explicit term enumeration ONLY in small controls, never in verifier.
    c=0
    for ts in product(range(k),repeat=j):
        v=1
        for a,z in enumerate(trains):
            w=tuple((t,letter[a])for t,letter in zip(ts,word))
            v&=evaluate(z.initial,z.layers,z.final,w)
        c^=v
    ref=1
    for x,y,z in word:ref&=T[(x*d[1]+y)*d[2]+z]
    return c^ref

def train_wire(z,k,d,j):
    from itertools import chain
    if not goodtrain(z,k,d,j):raise ValueError
    widths=W.frame([(1,)*w for w in z.widths])
    def bits(v,w):return tuple((v>>i)&1 for i in range(w))
    layerbits=[tuple(chain.from_iterable(bits(row,z.widths[r+1]) for t in range(k)for x in range(d)for row in z.layers[r][t,x])) for r in range(j)]
    return W.frame([widths,bits(z.initial,z.widths[0]),bits(z.final,z.widths[-1]),W.frame(layerbits)])

def parse_train(w,k,d,j,maxwidth):
    fs=W.parseframes(w,4)
    if fs is None:return None
    wa=W.parseframes(fs[0],j+1);layers=W.parseframes(fs[3],j)
    if wa is None or layers is None or any(not a or len(a)>maxwidth or not all(a) for a in wa):return None
    widths=tuple(map(len,wa))
    if len(fs[1])!=widths[0] or len(fs[2])!=widths[-1]:return None
    def val(b):return sum(v<<i for i,v in enumerate(b))
    out=[]
    for r,ls in enumerate(layers):
        w,v=widths[r:r+2]
        if len(ls)!=k*d*w*v:return None
        offset=0;mat={}
        for t in range(k):
            for x in range(d):
                mat[t,x]=tuple(val(ls[offset+i*v:offset+(i+1)*v]) for i in range(w))
                offset+=w*v
        out.append(mat)
    return Train(widths,val(fs[1]),val(fs[2]),out)

def compact_input(F0,j):
    if type(j)is not int or j<1:raise ValueError
    return W.mark(W.frame([F0,(1,)*j]))

def compact_parse(F,growing=False):
    f=W.parseframes(W.unmark(F),2)
    if f is None or not f[1] or not all(f[1]):return None
    F0,j=f[0],len(f[1])
    v=A.U.decode(F0,1)
    if v is None:return None
    z=A.B.decode(v[0],1)
    if z is None:return None
    n,k,m,c,T,mask,cp=z;s=n-c-1
    if growing and j<c-1:return None
    if s<A.safe_scalar(k-s,k-n,j):return None
    if not A.U.guard(F0,1) or structural(T,n,m,c) is None:return None
    return T,(n,n,n),k,j

def compact_witness(trains,d,k,j):
    return W.mark(W.frame([train_wire(z,k,x,j)for x,z in zip(d,trains)]))

def compact_verify(F,w,growing=False):
    if W.parseframes(W.unmark(w),3) is None:return False
    inp=compact_parse(F,growing)
    if inp is None:return False
    T,d,k,j=inp;ws=W.parseframes(W.unmark(w),3)
    if ws is None:return False
    # Finite explicit width cap makes this literal NP witness relation.
    tr=[parse_train(u,k,x,j,len(F))for u,x in zip(ws,d)]
    if any(z is None for z in tr):return False
    return full_mismatch(T,d,k,j,tr) is None


def compact_verify_growing(F,w):
    return compact_verify(F,w,True)

def compact_sat_map(F,growing=True):
    """Uniform polynomial-size base descriptor; NO powered allocation.
    The actual base can still be a huge polynomial, not a practical benchmark.
    """
    raw=W.unmark(F)
    if raw is None:return W.mark(())
    try:n0,D=A.U.dag(raw);R=A.ST.compile_system(D.eqs)
    except (ValueError,IndexError,AssertionError,TypeError):return W.mark(())
    j=R.dim[2]-1 if growing else 1
    return compact_input(A.base(raw,j,1)[5],j)

def compact_sat_up(F,w,growing=True):
    """Val→exact canonical width-one product-factor witness."""
    from canon import Plan,reference_base
    raw,x=W.unmark(F),W.unmark(w)
    if raw is None or x is None or not A.N.raw_verify(raw,x):return ()
    base=Plan(raw,1,1);j=base.q if growing else 1
    plan=Plan(raw,j,1);terms=reference_base(plan,plan.eval(x))
    tr=[scalar_train(terms,a,j)for a in range(3)]
    return compact_witness(tr,(plan.n,)*3,plan.k,j)

def width1_terms(tr,d,k,r):
    return [tuple(tuple(z.layers[r][t,x][0] for x in range(n)) for z,n in zip(tr,d))for t in range(k)]

def compact_verify_width1(F,w,growing=True):
    """Special alphabet: product factors across digits. By a nonzero base
    anchor, full powered equality iff EACH layer's local CP equals T."""
    ws=W.parseframes(W.unmark(w),3)
    if ws is None:return False
    inp=compact_parse(F,growing)
    if inp is None:return False
    T,d,k,j=inp
    tr=[parse_train(u,k,n,j,1)for u,n in zip(ws,d)]
    if any(z is None or z.initial!=1 or z.final!=1 for z in tr):return False
    return all(P.check(T,d,width1_terms(tr,d,k,r),A.mul2)for r in range(j))

def compact_sat_down_width1(F,w,growing=True):
    """Actual FP projection for the exact source image and width-one class.
    Only first local CP is necessary, never the powered factors."""
    raw=W.unmark(F);ws=W.parseframes(W.unmark(w),3)
    if raw is None or ws is None:return ()
    try:n0,D=A.U.dag(raw);R=A.ST.compile_system(D.eqs)
    except (ValueError,IndexError,AssertionError,TypeError):return ()
    j=R.dim[2]-1 if growing else 1
    dat=A.base(raw,j,1);n=dat[4].d[0];k=len(dat[4].terms);d=(n,n,n)
    tr=[parse_train(u,k,n,j,1)for u in ws]
    if any(z is None or z.initial!=1 or z.final!=1 for z in tr):return ()
    # Projecting first slot is sound for every accepted width-one witness.
    first=W.mark(P.pack(width1_terms(tr,d,k,0)))
    return A.U.project(raw,first,dat[:6],1)
