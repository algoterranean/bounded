"""Actual arbitrary guarded base ↔ variable-power width-one C1 witness maps.
No original SAT descriptor or dense power. Scalar repadding uses actual CPs.
"""
from pathlib import Path
import sys
RDIR=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(RDIR/'C3281_C3288/ROOT3287'))
from sumtrain import A,P,W,compact_input,compact_parse,compact_witness,compact_verify_width1,scalar_train,parse_train,width1_terms,structural

def base_parse(F):
    dec=A.U.decode(F,1)
    if dec is None:return None
    b,cell,up=dec;z=A.B.decode(b,1)
    if z is None:return None
    n,k,m,c,T,mask,cp=z
    if not A.U.guard(F,1) or structural(T,n,m,c) is None:return None
    return n,k,m,c,T,mask,cp,cell,up

def base_verify(F,w):
    z=base_parse(F);raw=W.unmark(w)
    if z is None or raw is None:return False
    n,k,m,c,T,*_=z
    if len(raw)!=3*n*k:return False
    return P.check(T,(n,)*3,P.unpack(raw,(n,)*3),A.mul2)

def repad(F,j):
    """j is physically unary at interface; internal integer only after decode.
    A fixed FP schedule selects j; callers do not accept a huge binary claim.
    """
    z=base_parse(F)
    if z is None or type(j)is not int or j<1:return None
    n,k,m,c,T,mask,cp,cell,up=z;s=n-c-1
    extra=max(0,A.safe_scalar(k-s,k-n,j)-s)
    # Existing base GF4 decomposition and actual U=T+E binary decomposition.
    if not extra:return F,z,None
    dims=(n,)*3;dim,ct,axis=P.diag_core(extra)
    W4=P.pad(T,dims,P.unpack(cp,dims),dim,ct,axis)
    U=bytearray(T);U[(cell*n+cell)*n+c-1]^=1
    U2=P.pad(U,dims,P.unpack(up,dims),dim,ct,axis)
    nn=W4.d[0];kk=len(W4.terms)
    b=A.B.packet(nn,kk,m,c,W4.T,mask+(1,)*extra,P.pack(W4.terms))
    v=A.U.packet(b,cell,U2.terms)
    return v,z,W4

def to_compact(F,j):
    z=repad(F,j)
    return W.mark(())if z is None else compact_input(z[0],j)

def up(F,w,j):
    z=repad(F,j);raw=W.unmark(w)
    if z is None or raw is None:return ()
    dst,old,pad=z;n,k,m,c,T,*_=old;d=(n,)*3
    if len(raw)!=3*n*k:return ()
    terms=P.unpack(raw,d)
    if not P.check(T,d,terms,A.mul2):return ()
    if pad is not None:
        shape,ct,ax=P.diag_core(pad.core[0])
        terms=P.pad(T,d,terms,shape,ct,ax).terms
    n2=len(terms[0][0]);k2=len(terms)
    return compact_witness([scalar_train(terms,a,j)for a in range(3)],(n2,)*3,k2,j)

def down(F,v,j):
    z=repad(F,j);ws=W.parseframes(W.unmark(v),3)
    if z is None or ws is None:return ()
    dst,old,pad=z;n,k,m,c,T,*_=old
    n2=n if pad is None else pad.d[0];k2=k if pad is None else len(pad.terms)
    ts=[parse_train(w,k2,n2,j,1)for w in ws]
    if any(t is None or t.initial!=1 or t.final!=1 for t in ts):return ()
    factors=width1_terms(ts,(n2,)*3,k2,0)
    T2=T if pad is None else pad.T
    if not P.check(T2,(n2,)*3,factors,A.mul2):return ()
    if pad is not None:factors,_=P.reverse(pad,factors,A.mul2,lambda _:1)
    return W.mark(P.pack(factors)) if P.check(T,(n,)*3,factors,A.mul2) else ()

def from_compact(F):
    fs=W.parseframes(W.unmark(F),2)
    if fs is None or compact_parse(F,True) is None:return W.mark(())
    return fs[0]

def local_cp(F,w):
    """Accepted genuine compact C1 -> actual first local base CP, no provenance."""
    inp=compact_parse(F,True);ws=W.parseframes(W.unmark(w),3)
    if inp is None or ws is None:return ()
    T,d,k,j=inp;ts=[parse_train(u,k,n,j,1)for n,u in zip(d,ws)]
    if any(t is None or t.initial!=1 or t.final!=1 for t in ts):return ()
    fs=width1_terms(ts,d,k,0)
    return W.mark(P.pack(fs)) if P.check(T,d,fs,A.mul2) else ()

def repeat_cp(F,w):
    """Any actual valid base CP on erased-j descriptor -> compact reply."""
    inp=compact_parse(F,True);raw=W.unmark(w)
    if inp is None or raw is None:return ()
    T,d,k,j=inp
    if len(raw)!=k*sum(d):return ()
    fs=P.unpack(raw,d)
    if not P.check(T,d,fs,A.mul2):return ()
    return compact_witness([scalar_train(fs,a,j)for a in range(3)],d,k,j)

def toy_base():
    # Genuine guarded structural base with no provenance/RawParser witness.
    # Three rank-one derivatives; 2-square pivot; T and its one-cell update
    # have explicit minimal CPs. Equalizer + scalar padding actual.
    a,c=3,4;m=1;d=(a,a,c)
    def e(n,x):return P.unit(n,x)
    terms=[(e(a,0),e(a,2),e(c,0)),(e(a,2),e(a,0),e(c,1)),(e(a,2),e(a,2),e(c,2)),(e(a,0),e(a,0),e(c,3)),(e(a,1),e(a,1),e(c,3))]
    T=bytearray(a*a*c)
    for x,y,z in terms:
        for i in range(a):
            for j in range(a):
                for h in range(c):T[(i*a+j)*c+h]^=x[i]*y[j]*z[h]
    U=bytearray(T);U[(2*a+2)*c+3]^=1
    ut=list(terms);ut[2]=(ut[2][0],ut[2][1],(0,0,1,1))
    shape,ct,ax=P.eq_core(a,c)
    v=P.pad(T,d,terms,shape,ct,ax);u=P.pad(U,d,ut,shape,ct,ax)
    shape,ct,ax=P.diag_core(1);v=P.pad(v.T,v.d,v.terms,shape,ct,ax);u=P.pad(u.T,u.d,u.terms,shape,ct,ax)
    n=v.d[0];k=len(v.terms);mask=tuple(int(i in (2,3,4,5))for i in range(n))
    fb=A.B.packet(n,k,m,c,v.T,mask,P.pack(v.terms))
    return A.U.packet(fb,2,u.terms),W.mark(P.pack(v.terms))
