"""Guarded field-descent rank language, literal D3202/D3170 maps.
Exterior a>=1 fixed. Dense packets; polynomial but large padded outputs.
"""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
for p in ['C3225_C3232/ROOT3231','C3201_C3208/D3202','C3169_C3176/D3170','C3193_C3200/D3194']:
    sys.path.insert(0,str(R/p))
import rank_codec as W
import parity3202 as S
import pad_transport as P
import pencil as X
N=S.N;Q=S.Q;ST=S.ST
mul2=S.mulfield(0b11);mul4=S.mulfield(0b111)
def inv4(x):
    return next(z for z in (1,2,3) if mul4(x,z)==1)

def packet(n,k,m,s0,T,mask,w4):
    return W.mark(W.frame([W.nb(n),(1,)*k,W.nb(m),W.nb(s0),T,mask,W.bits(w4,2)]))

def decode(F,a):
    if type(a)is not int or a<1:return None
    fs=W.parseframes(W.unmark(F),7)
    if fs is None:return None
    n,m,s0=(W.ni(fs[i]) for i in (0,2,3))
    k=len(fs[1])
    if any(x is None for x in (n,m,s0)) or n<1 or m<1 or not all(fs[1]):return None
    old=3*m;d=k-n
    if not(s0>old and n>=s0+1 and d>=2*m and d**a<=n):return None
    if len(fs[4])!=n**3 or len(fs[5])!=n or len(fs[6])!=6*k*n:return None
    T=bytes(fs[4]);mask=tuple(fs[5]);cp=W.vals(fs[6],2)
    return n,k,m,s0,T,mask,cp

def guard(F,a):
    z=decode(F,a)
    if z is None:return False
    n,k,m,s0,T,mask,cp=z;old=3*m
    p=s0-old+1;side=s0+1;d=(n,n,n)
    # Every entry outside the original block must be exactly the literal
    # matrix-identity one-slice equalizer plus the scalar diagonal block.
    # Count actual nonzeros; verify expected nonzero cells, then check every
    # nonzero coordinate outside the core.
    for i in range(old,side):
        if T[(i*n+i)*n+s0]!=1:return False
    for i in range(side,n):
        if T[(i*n+i)*n+i]!=1:return False
    for i,j,h,v in P.nz(T,d):
        if i<old and j<old and h<s0:continue
        if i==j and old<=i<side and h==s0:continue
        if i==j==h and side<=i<n:continue
        return False
    # Literal common 2m × 2m pivot block of all core slices.
    piv=[i for i in range(old) if i%3!=2]
    for i,j in product(piv,repeat=2):
        row=T[(i*n+j)*n:(i*n+j)*n+s0]
        if sum(row)!=int(i==j) or row[-1]!=int(i==j):return False
    if P.flat_ranks(T,d)!=d:return False
    hs=[i for i,b in enumerate(mask) if b]
    A=X.row_mask(Q.mat(T,d,hs),n)
    if X.inverse(A) is None:return False
    if not P.check(T,d,P.unpack(cp,d),mul4):return False
    return True

def verify(F,w,a):
    z=decode(F,a)
    if z is None or not guard(F,a):return False
    n,k,m,s0,T,mask,cp=z;v=W.unmark(w)
    if v is None or len(v)!=k*3*n:return False
    return P.check(T,(n,n,n),P.unpack(v,(n,n,n)),mul2)

def build(raw,power,extra=1):
    F,D=S.build(raw);R=ST.compile_system(D.eqs);d=R.dim;n0=d[0];s0=d[2]
    m=n0//3;delta=R.k-n0
    a,ok=Q.evaluate(D,[0]*D.n,2,mul4);assert ok
    W4=P.unpack(R.witness(a,mul4),d);assert R.check_witness(P.pack(W4),mul4)
    shape,core,axis=P.eq_core(n0,s0)
    Q0=P.pad(R.T,d,W4,shape,core,axis)
    pad=max(extra,delta**power-Q0.d[0])
    shape2,core2,axis2=P.diag_core(pad)
    Q1=P.pad(Q0.T,Q0.d,Q0.terms,shape2,core2,axis2)
    hs=Q.checked(D,R)+[s0]+list(range(Q0.d[0],Q1.d[0]))
    mask=tuple(int(i in hs)for i in range(Q1.d[0]))
    return (D,R,Q0,Q1,packet(Q1.d[0],len(Q1.terms),m,s0,Q1.T,mask,P.pack(Q1.terms)))
def lift(raw,x,data):
    D,R,Q0,Q1,_=data
    if not N.raw_verify(raw,x):return ()
    a,ok=Q.evaluate(D,x,0,mul2);assert ok
    w=P.unpack(R.witness(a,mul2),R.dim)
    # Reuse actual core data; projections independent of witness.
    shape,core,axis=P.eq_core(R.dim[0],R.dim[2]);U0=P.pad(R.T,R.dim,w,shape,core,axis)
    sd,ct,ax=P.diag_core(Q1.d[0]-U0.d[0]);U1=P.pad(U0.T,U0.d,U0.terms,sd,ct,ax)
    return W.mark(P.pack(U1.terms))
def project(raw,w,data):
    D,R,Q0,Q1,F=data
    t=P.unpack(W.unmark(w),Q1.d)
    if not P.check(Q1.T,Q1.d,t,mul2):return ()
    u,_=P.reverse(Q1,t,mul2,lambda _:1)
    v,_=P.reverse(Q0,u,mul2,lambda _:1)
    wr=P.pack(v);assert R.check_witness(wr,mul2)
    sol=ST.extract_solution(R,wr,mul2,lambda _:1)
    x=tuple(sol[i]for i in range(D.n));assert N.raw_verify(raw,x)
    return W.mark(x)

# Fixed totalized witness maps (valid descriptors only reach expensive maps).
# For each fixed a malformed marked SAT raw maps to the one fixed negative
# constructed descent image of an empty clause.
def sat_map(F,a):
    raw=W.unmark(F)
    if raw is None:return build(N.encode_formula([[]]),a)[-1]
    try:S.Raw.parse_raw(tuple(raw)+(1,))
    except (ValueError,IndexError,AssertionError,TypeError):
        raw=N.encode_formula([[]])
    return build(raw,a)[-1]
def sat_up(F,w,a):
    raw=W.unmark(F);x=W.unmark(w)
    if raw is None or x is None or not N.raw_verify(raw,x):return ()
    data=build(raw,a);return lift(raw,x,data)
def sat_down(F,v,a):
    raw=W.unmark(F)
    if raw is None:return ()
    try:S.Raw.parse_raw(tuple(raw)+(1,))
    except (ValueError,IndexError,AssertionError,TypeError):return ()
    data=build(raw,a)
    return project(raw,v,data) if verify(data[-1],v,a) else ()

def rank_reduce(F,a):
    if not guard(F,a):return None
    n,k,m,s0,T,mask,cp=decode(F,a)
    sys.path.insert(0,str(R/'C3217_C3224/D3218'))
    from rank_sat import Reduction
    return Reduction(T,(n,n,n),k,0b11)
def rank_map(F,a):
    r=rank_reduce(F,a)
    return W.mark(r.raw if r is not None else N.encode_formula([[]]))
def rank_up(F,w,a):
    if not verify(F,w,a):return ()
    r=rank_reduce(F,a);return W.mark(r.up(W.unmark(w)))
def rank_down(F,v,a):
    r=rank_reduce(F,a);w=W.unmark(v)
    if r is None or w is None or not N.raw_verify(r.raw,w):return ()
    return W.mark(r.down(w))
