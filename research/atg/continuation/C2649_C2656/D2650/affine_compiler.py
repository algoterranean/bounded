"""Exact common-tail positive affine source compilation."""
import sys
from pathlib import Path
root=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(root/'C2641_C2648'/'D2642'),str(root/'C2633_C2640'/'D2634')]
from arith_compiler import *
def addVec(d,A,B,z):
    out=[];c=z
    for a,b in zip(A,B):
        u=d.xor(a,b)
        out.append(d.xor(u,c))
        c=d.bor(d.band(a,b),d.band(u,c))
    return out,c

def affine_code_table(N,G,ell,replies,weights):
    """replies [(actual code, irregular rows)], nonnegative fixed weights."""
    a=sum(weights);assert a>0 and len(replies)==len(weights)
    w=(N+G).bit_length();B=1<<w
    h=2*max(r for _,r in replies);p=w*h;D=2*G
    assert h<=D and a<B
    lowMask=(1<<p)-1
    low=sum(coef*(c&lowMask) for coef,(c,_) in zip(weights,replies))
    lowPart=low&lowMask;carry=low>>p
    assert carry<a
    changes=[(h,carry)]
    for j in range(h,D):
        digit=N+j//2-1
        assert all((c>>(w*j))&(B-1)==digit for c,_ in replies)
        new=(a*digit+carry)//B
        if new!=carry:changes.append((j+1,new))
        carry=new
    assert len(changes)-1<=2*(a-1)
    value=sum(coef*c for coef,(c,_) in zip(weights,replies))
    assert value.bit_length()<=1<<ell
    d=DAG(N);z,o=const_pair(d);addr=list(range(ell))
    q,rem=divConst(d,addr,w,z,o)
    row=q[1:]+[z]
    parent,_=addConst(d,row,N-1,z,o)
    # a fixed sum of field digits, truncated to low w bits.
    pj=(parent+[z]*w)[:w];sv=[z]*w
    for _ in range(a):sv,_=addVec(d,sv,pj,z)
    cv=[z]*w
    for k,(lo,c) in enumerate(changes):
        hi=changes[k+1][0] if k+1<len(changes) else D
        if lo==hi:continue
        g=d.band(d.neg(guard_lt(d,q,lo,z,o)),guard_lt(d,q,hi,z,o))
        for b in range(w):
            if c>>b&1:cv[b]=d.bor(cv[b],g)
    sv,_=addVec(d,sv,cv,z)
    bit=z
    for b in range(w):bit=d.bor(bit,d.band(guard_eq(d,rem,b,z,o),sv[b]))
    out=d.band(bit,d.band(d.neg(guard_lt(d,addr,p,z,o)),guard_lt(d,addr,w*D,z,o)))
    # Explicit short, irregular low block and high carry bits.
    for i in range(p):
        if lowPart>>i&1:out=d.bor(out,guard_eq(d,addr,i,z,o))
    for i in range(carry.bit_length()):
        if carry>>i&1:out=d.bor(out,guard_eq(d,addr,w*D+i,z,o))
    return d,d.band(out,o),value,changes
