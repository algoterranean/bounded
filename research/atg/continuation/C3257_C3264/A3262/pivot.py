"""Actual coefficient-pivot reverse on ROOT3255 merged CP; no rank oracle."""
from pathlib import Path
from itertools import product
import sys
D=Path(__file__).resolve().parents[2];sys.path.insert(0,str(D/'C3249_C3256/ROOT3255'))
from power3255 import *
from random import Random
def bitdot(a,b):return (a&b).bit_count()%2
def pivots(rows,n):
    R=list(rows);d=len(R);p=0;js=[];E=[1<<i for i in range(d)]
    for j in range(n):
        i=next((i for i in range(p,d)if R[i]>>j&1),None)
        if i is None:continue
        R[i],R[p]=R[p],R[i];E[i],E[p]=E[p],E[i]
        for l in range(d):
            if l!=p and R[l]>>j&1:R[l]^=R[p];E[l]^=E[p]
        js.append(j);p+=1
        if p==d:break
    # explicit row-product invariant and pivot columns I
    for i in range(d):
        assert R[i]==xor_all(rows[h]for h in range(d)if E[i]>>h&1)
    for i,j in enumerate(js):
        assert all((R[h]>>j&1)==(h==i)for h in range(d))
    return R,E,js
def xor_all(v):
    z=0
    for a in v:z^=a
    return z
def matrix_bits(core,M):
    a,b,c=core.dim;n=M*a;q=len(core.matrices)
    D=[]
    for t in range(M):
        for I,J in core.matrices:
            D.append(sum(1<<((t*a+i)*n+t*a+j)for i in I for j in J))
    C=sum(1<<((t*a+i)*n+t*a+j)for t in range(M)for i in range(a)for j in range(a)if core.constants[i*a+j])
    return D,C,n
def extract(core,terms,M):
    D,C,n=matrix_bits(core,M);d=len(D);r=len(terms)
    B=[matbit(x,y)for x,y,_ in terms]
    S=[sum((z[i]&1)<<j for j,(_,_,z)in enumerate(terms))for i in range(d)]
    c=sum((z[-1]&1)<<j for j,(_,_,z)in enumerate(terms))
    assert all(D[i]==xor_all(B[j]for j in range(r)if S[i]>>j&1)for i in range(d))
    assert C==xor_all(B[j]for j in range(r)if c>>j&1)
    R,E,J=pivots(S,r);assert len(J)==d
    # c_J * row transform = c_J S_J^-1
    alpha=xor_all(E[i]for i,j in enumerate(J)if c>>j&1)
    beta=c^xor_all(S[i]for i in range(d)if alpha>>i&1)
    assert all(not(beta>>j&1)for j in J)
    A=C^xor_all(D[i]for i in range(d)if alpha>>i&1)
    assert A==xor_all(B[j]for j in range(r)if beta>>j&1)
    assert beta.bit_count()<=r-d
    q=len(core.matrices);sols=[];fail=0
    for t in range(M):
        s={i:alpha>>(t*q+i)&1 for i in range(q)}
        if all(ST.eval_eq(e,s,mul2)for e in core.normalized):
            sols.append((t,{x:s[i]for x,i in core.central.items()}))
        else:fail+=1
    return A,alpha,sols,len(J),beta.bit_count(),fail
# Actual small pure-power fixture with known canonical and mixed factor CPs,
# not large-padded theorem threshold. Check actual retained tensor first.
core=ST.compile_system([('add',2,0,1)]);a,b,c=core.dim;j=2;s=1
w=core.witness({0:1,1:1,2:0},mul2)
shape,ct,ax=P.eq_core(a,c);V0=P.pad(core.T,core.dim,P.unpack(w,core.dim),shape,ct,ax)
shape,ct,ax=P.diag_core(s);V1=P.pad(V0.T,V0.d,V0.terms,shape,ct,ax)
n=V1.d[0];d=n**j;T=power_tensor(V1.T,n,j);w=power_terms(V1.terms,j,mul2)
K,M=retained(n,a,c,s,j)
p0=K[0][0];rm=next(i for i in range(d)if i not in set(K[0]))
mix=(tuple(int(i in (p0,rm))for i in range(d)),P.unit(d,K[1][0]),P.unit(d,K[2][0]))
for src in (w,[mix,mix]+w):
    assert P.check(T,(d,d,d),src,mul2)
    v=merge_constants(project_complement(src,d,K),M,c)
    A,alpha,sols,piv,rem,fail=extract(core,v,M)
    assert sols and all(z[2]==(z[0]^z[1])for _,z in sols)
    print("actual merged power",len(src),len(v),"coefficient pivots",piv,"residual factors",rem,"solutions",len(sols),"failed",fail,flush=True)
# Actual original raw fixture j=1 with genuine Root3255 guard/lift.
raw=N.encode_formula([]);data=base(raw,1,1);n0,dag,core,W0,W1,F,s=data
w=U.lift(raw,(),data[:6]);assert U.verify(F,w,1)
keep,M=retained(W1.d[0],core.dim[0],core.dim[2],s,1)
v=merge_constants(project_complement(P.unpack(W.unmark(w),W1.d),W1.d[0],keep),M,core.dim[2])
A,alpha,sols,piv,rem,fail=extract(core,v,M)
assert sols and N.raw_verify(raw,tuple(sols[0][1][i]for i in range(n0)))
print("actual native raw j1",len(v),"coefficient pivots",piv,"residual factors",rem,"Val",len(sols))
