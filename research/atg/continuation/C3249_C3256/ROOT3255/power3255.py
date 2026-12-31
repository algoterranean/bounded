"""Pure powers of actual ST + scalar padding; paid CP extraction.
All algorithms run polynomially in explicit dense inputs for fixed exterior j.
Huge theorem-scale powers are NOT allocated by the smoke controls.
"""
from pathlib import Path
from itertools import product
from types import SimpleNamespace
import sys
RDIR=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(RDIR/'C3241_C3248/ROOT3247'))
import update3247 as U
B,W,P,Q,N,ST=U.B,U.W,U.P,U.Q,U.N,U.ST
mul2,mul4=U.mul2,U.mul4

def safe_scalar(k0,delta,j):
    assert j>=1 and k0>=1 and delta>=0
    return max(1,(2*delta+2)*(j-1)*k0)

def bounds(n,k,s,j):
    assert n>=1 and k>=n and s>=1 and j>=1
    d=k-n; k0=k-s
    assert s>=safe_scalar(k0,d,j)
    M=j*s**(j-1)
    lo=n**j+M*(d+1)
    # Exact doubled inequality; at least M/2 absolute extra rank.
    assert 2*lo>=2*k**j+M
    return M,lo

def flat(digits,n):
    out=0
    for x in digits:out=out*n+x
    return out

def retained(n,a,c,s,j):
    """All selected components with exactly one original rectangular core,
    all other factors in individual pure scalar slots. Corresponding copy
    order is identical in all three modes."""
    assert a<=n-s and c<=n-s
    K=[[],[],[]]
    scalars=range(n-s,n)
    for t in range(j):
        for ss in product(scalars,repeat=j-1):
            for mode,l in enumerate((a,a,c)):
                K[mode].extend(flat(ss[:t]+(x,)+ss[t:],n)for x in range(l))
    M=j*s**(j-1)
    assert tuple(map(len,K))==(M*a,M*a,M*c)
    assert all(len(set(z))==len(z)for z in K)
    return K,M

def project_complement(terms,n,keep):
    """Use original actual mixed-factor padding elimination after reindexing
    each mode into retained + complementary coordinates. All excluded blocks
    are first-concise, so rank of removed first marginal equals its width."""
    sets=list(map(set,keep))
    other=[tuple(x for x in range(n)if x not in K)for K in sets]
    order=[tuple(K)+O for K,O in zip(keep,other)]
    d=tuple(map(len,keep));s=tuple(map(len,other))
    v=[tuple(tuple(t[i][x]for x in order[i])for i in range(3))for t in terms]
    if s[0]==0:return v
    fake=SimpleNamespace(axis=0,old=d,core=s,q=s[0])
    out,mix=P.reverse(fake,v,mul2,lambda _:1)
    assert len(out)==len(terms)-s[0]
    return out

def merge_constants(terms,M,c):
    """Actual third-mode linear map from separate constants to one common."""
    out=[]
    for x,y,z in terms:
        assert len(z)==M*c
        w=tuple(z[i*c+j]for i in range(M)for j in range(c-1))
        tail=sum(z[(i+1)*c-1]for i in range(M))%2
        out.append((x,y,w+(tail,)))
    return out

def matbit(x,y):
    col=sum(int(v)<<j for j,v in enumerate(y))
    return sum(col<<(i*len(y))for i,v in enumerate(x)if v)

def bit_extract(R,terms,M):
    """Extend independent block derivative basis by submitted CP matrix
    factors; recover affine coordinates of merged constant. Uses bitset
    Gaussian elimination, not an ambient SAT oracle."""
    a,b,c=R.dim;assert a==b
    n=M*a;q=len(R.matrices);d=M*q
    piv={}
    def reduce(v):
        co=0
        while v:
            j=v.bit_length()-1
            if j not in piv:break
            u,k=piv[j];v^=u;co^=k
        return v,co
    def push(v,i):
        w,co=reduce(v)
        if not w:return False
        piv[w.bit_length()-1]=(w,co^(1<<i));return True
    for z in range(M):
        o=z*a
        for i,(rs,cs)in enumerate(R.matrices):
            v=sum(1<<((o+r)*n+o+j)for r in rs for j in cs)
            assert push(v,z*q+i)
    C=sum(1<<((z*a+i)*n+z*a+j)for z in range(M)for i in range(a)for j in range(a)if R.constants[i*a+j])
    for j,t in enumerate(terms):push(matbit(t[0],t[1]),d+j)
    v,co=reduce(C);assert v==0
    out=[]
    for z in range(M):
        s={i:(co>>(z*q+i))&1 for i in range(q)}
        if all(ST.eval_eq(e,s,mul2)for e in R.normalized):
            out.append((z,{x:s[i]for x,i in R.central.items()}))
    return out,len(piv)-d

def kronvec(x,y,mul):
    return tuple(mul(a,b)for a in x for b in y)

def power_terms(terms,j,mul):
    if j==1:return list(terms)
    out=terms
    for _ in range(j-1):
        out=[tuple(kronvec(a,b,mul)for a,b in zip(x,y))for x in out for y in terms]
    return out

def power_tensor(T,n,j):
    if j==1:return T
    nz0=P.nz(T,(n,n,n));d=n**j
    out=bytearray(d**3)
    for tt in product(nz0,repeat=j):
        i,l,h=(flat(tuple(v[k]for v in tt),n)for k in range(3))
        out[(i*d+l)*d+h]=1
    return bytes(out)

def base(raw,j,a):
    n0,D=U.dag(raw);R=ST.compile_system(D.eqs)
    sx=D.evaluate([0]*D.n,0,mul2);s4,ok=Q.evaluate(D,[0]*D.n,2,mul4);assert ok
    V,Uterms,cell=U.almost_witness(R,sx)
    a0,c0=R.dim[0],R.dim[2];delta=R.k-a0
    shape,core,axis=P.eq_core(a0,c0);V0=P.pad(V,R.dim,Uterms,shape,core,axis)
    W0=P.pad(R.T,R.dim,P.unpack(R.witness(s4,mul4),R.dim),shape,core,axis)
    k0=len(W0.terms);s=max(safe_scalar(k0,delta,j),delta**a-W0.d[0],1)
    shape,core,axis=P.diag_core(s)
    V1=P.pad(V0.T,V0.d,V0.terms,shape,core,axis);W1=P.pad(W0.T,W0.d,W0.terms,shape,core,axis)
    n=W1.d[0];k=len(W1.terms);assert k-n==delta
    hs=Q.checked(D,R)+[c0]+list(range(W0.d[0],n))
    mask=tuple(int(i in hs)for i in range(n))
    root=B.packet(n,k,a0//3,c0,W1.T,mask,P.pack(W1.terms))
    F=U.packet(root,cell,V1.terms)
    return n0,D,R,W0,W1,F,s

def packet(raw,j,a):
    data=base(raw,j,a);W1=data[4]
    return W.mark(W.frame([data[5],power_tensor(W1.T,W1.d[0],j)])),data

def decode(F,j,a):
    parts=W.parseframes(W.unmark(F),2)
    if parts is None:return None
    data,X=parts
    v=U.decode(data,a)
    if v is None:return None
    n,k,m,c,T,mask,cp=B.decode(v[0],a)
    s=n-c-1
    if j<1 or s<safe_scalar(k-s,k-n,j) or len(X)!=n**(3*j):return None
    return data,X,n,k,m,c,s

def guard(F,j,a):
    z=decode(F,j,a)
    if z is None:return False
    data,X,n,k,m,c,s=z
    if not U.guard(data,a):return False
    core=U.decode(data,a)[0]
    T=B.decode(core,a)[4]
    return bytes(X)==power_tensor(T,n,j)

def verify(F,w,j,a):
    if not guard(F,j,a):return False
    _,X,n,k,m,c,s=decode(F,j,a);v=W.unmark(w);d=n**j
    return v is not None and len(v)==3*d*k**j and P.check(bytes(X),(d,d,d),P.unpack(v,(d,d,d)),mul2)

def sat_map(F,j,a):
    raw=W.unmark(F)
    if raw is not None:
        try:U.S.Raw.parse_raw(tuple(raw)+(1,))
        except (ValueError,IndexError,AssertionError,TypeError):raw=None
    return packet(raw if raw is not None else N.encode_formula([[]]),j,a)[0]

def sat_up(F,w,j,a):
    raw=W.unmark(F);x=W.unmark(w)
    if raw is None or x is None or not N.raw_verify(raw,x):return ()
    data=base(raw,j,a);W1=data[4]
    v=U.lift(raw,x,data[:6])
    return W.mark(P.pack(power_terms(P.unpack(W.unmark(v),W1.d),j,mul2)))

def sat_down(F,v,j,a):
    raw=W.unmark(F)
    if raw is None:return ()
    try:U.S.Raw.parse_raw(tuple(raw)+(1,))
    except (ValueError,IndexError,AssertionError,TypeError):return ()
    X,data=packet(raw,j,a);n0,D,R,W0,W1,F0,s=data
    if not verify(X,v,j,a):return ()
    n=W1.d[0];d=n**j
    keep,M=retained(n,R.dim[0],R.dim[2],s,j)
    terms=P.unpack(W.unmark(v),(d,d,d));terms=project_complement(terms,d,keep)
    terms=merge_constants(terms,M,R.dim[2])
    sols,rank=bit_extract(R,terms,M)
    assert sols and rank<M*(2*(R.dim[0]//3)+1)
    x=tuple(sols[0][1][i]for i in range(n0));assert N.raw_verify(raw,x)
    return W.mark(x)

def rank_reduce(F,j,a):
    if not guard(F,j,a):return None
    _,X,n,k,m,c,s=decode(F,j,a)
    sys.path.insert(0,str(RDIR/'C3217_C3224/D3218'))
    from rank_sat import Reduction
    return Reduction(bytes(X),(n**j,)*3,k**j,0b11)
def rank_map(F,j,a):
    r=rank_reduce(F,j,a)
    return W.mark(r.raw if r is not None else N.encode_formula([[]]))
def rank_up(F,w,j,a):
    if not verify(F,w,j,a):return ()
    r=rank_reduce(F,j,a);return W.mark(r.up(W.unmark(w)))
def rank_down(F,v,j,a):
    r=rank_reduce(F,j,a);w=W.unmark(v)
    if r is None or w is None or not N.raw_verify(r.raw,w):return ()
    return W.mark(r.down(w))
