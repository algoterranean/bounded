"""Signed ST guarded quadratic extension over every fixed base field."""
from pathlib import Path
import sys
from itertools import product
from collections import Counter
from dataclasses import dataclass
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C3233_C3240/D3234'),str(base/'C3225_C3232/ROOT3231'),str(base/'C3169_C3176/D3170')]
from oddfield import Field
import st_field as S
import rank_odd as R
import rank_codec as W
import pad_transport as P

class Extension:
    def __init__(self,K):
        self.K=K;self.q=K.q*K.q;self.bits=(self.q-1).bit_length()
        self.b,self.c=next((b,c) for b,c in product(range(K.q),repeat=2)
            if all(K.add(K.add(K.mul(t,t),K.mul(b,t)),c)!=0 for t in range(K.q)))
        q=K.q
        def add(x,y):return K.add(x%q,y%q)+q*K.add(x//q,y//q)
        def neg(x):return K.neg(x%q)+q*K.neg(x//q)
        def mul(x,y):
            a,b=divmod(x,q);d,c=divmod(y,q)
            ad=K.mul(a,d)
            return K.sub(K.mul(b,c),K.mul(ad,self.c))+q*K.sub(K.add(K.mul(a,c),K.mul(b,d)),K.mul(ad,self.b))
        A=[[add(x,y)for y in range(self.q)]for x in range(self.q)]
        M=[[mul(x,y)for y in range(self.q)]for x in range(self.q)]
        N=[neg(x)for x in range(self.q)]
        self.add=lambda x,y:A[x][y];self.mul=lambda x,y:M[x][y];self.neg=lambda x:N[x]
        self.sub=lambda x,y:self.add(x,self.neg(y))
        inv={x:next(y for y in range(1,self.q)if self.mul(x,y)==1)for x in range(1,self.q)}
        self.inv=lambda x:inv[x]

class DAG:
    def __init__(self,raw,K,E):
        self.K=K;self.E=E
        self.n,F=S.parse_raw(raw);self.t=self.n;self.next=self.n+1;self.eqs=[];self.plan=[];self.final=set();self.constants={}
        self.zero=self.const(0);self.one=self.const(1)
        h=self.gate('add',self.gate('add',self.gate('mul',self.t,self.t),self.gate('mul',self.const(E.b),self.t)),self.const(E.c))
        def guard(z):
            y=self.gate('mul',h,z);w=self.gate('mul',y,self.one);self.final.add(w)
            self.eqs.append(('const',w,0,None))
        for x in range(self.n):
            # x^2-x, using w+x=x^2 as a genuine addition equation
            b=self.gate('mul',x,x)
            guard(self.diff(b,x))
        for C in F:
            p=self.one
            for x,pos in C:
                a=self.diff(self.one,x)if pos else x
                p=self.gate('mul',p,a)
            guard(p)
        # Exact count padding only: d=4a+b, m=e+a.  Add a
        # harmless chain of additions spaced so each fresh intermediate
        # is used in the next equation; raises b by one per additional link.
        count=Counter()
        for op,w,u,v in self.eqs:
            count.update([w] if op=='const' else [w,u]if op=='eq'else [w,u,v])
        need=max(0,3*len(self.eqs)-sum(count.values())-sum(z>1 for z in count.values()))
        if need:
            prev=self.one
            for _ in range(need+1):prev=self.gate('add',prev,self.one)
    def fresh(self):w=self.next;self.next+=1;return w
    def const(self,c):
        if c in self.constants:return self.constants[c]
        w=self.fresh();self.constants[c]=w;self.eqs.append(('const',w,c,None));self.plan.append(('const',w,c,None));return w
    def gate(self,op,a,b):
        w=self.fresh();self.eqs.append((op,w,a,b));self.plan.append((op,w,a,b));return w
    def diff(self,a,b):
        w=self.fresh();self.eqs.append(('add',a,b,w));self.plan.append(('sub',w,a,b));return w
    def eval(self,bits,t,f,anti=False):
        s={i:x for i,x in enumerate(bits)};s[self.t]=t
        for op,w,a,b in self.plan:
            v=a if op=='const' else f.add(s[a],s[b])if op=='add' else f.sub(s[a],s[b])if op=='sub' else f.mul(s[a],s[b])
            if anti:
                v=next(x for x in range(f.q) if x!=v and (w not in self.final or x!=0))
            s[w]=v
        return s
    def anti(self):
        # For q=2 use center one anti-value zero, making last multiplication
        # RHS zero. q>2 always have a value outside {RHS,0}.
        s=self.eval([0]*self.n,0,self.K,True)
        assert all(not S.eval_eq(e,s,self.K)for e in self.eqs)
        return s

def acc(out,i,v,f):
    if not v:return
    z=f.add(out.get(i,0),v)
    if z:out[i]=z
    elif i in out:del out[i]
def row_sub(a,b,s,f):
    a=dict(a)
    for i,v in b.items():acc(a,i,f.neg(f.mul(s,v)),f)
    return a
def push(piv,a,f):
    for j,b in sorted(piv.items()):
        if j in a:a=row_sub(a,b,a[j],f)
    if not a:return False
    j=min(a);u=f.inv(a[j]);piv[j]={i:f.mul(v,u)for i,v in a.items()}
    return True
def rank(rows,f):
    piv={}
    for a in rows:push(piv,a,f)
    return len(piv)
def inverse(A,f):
    n=len(A);P=[dict(a)|{n+i:1}for i,a in enumerate(A)]
    for i in range(n):
        j=next((j for j in range(i,n)if i in P[j]),None)
        if j is None:return None
        P[i],P[j]=P[j],P[i];a=f.inv(P[i][i]);P[i]={j:f.mul(a,v)for j,v in P[i].items()}
        for j in range(n):
            if j!=i and i in P[j]:P[j]=row_sub(P[j],P[i],P[j][i],f)
    return [{j-n:v for j,v in a.items()if j>=n}for a in P]
def mm(A,B,f):
    out=[]
    for a in A:
        r={}
        for j,v in a.items():
            for h,w in B[j].items():acc(r,h,f.mul(v,w),f)
        out.append(r)
    return out
def power(A,k,f):
    B=[{i:1}for i in range(len(A))]
    while k:
        if k&1:B=mm(B,A,f)
        k//=2
        if k:A=mm(A,A,f)
    return B
def detector(A,B,f):
    H=mm(inverse(A,f),B,f)
    return rank([row_sub(a,b,1,f)for a,b in zip(power(H,f.q,f),H)],f)

def entries(T,d):
    a,b,c=d
    for i,v in enumerate(T):
        if v:
            x,r=divmod(i,b*c);y,z=divmod(r,c)
            yield x,y,z,v
def contraction(T,d,mask,f):
    A=[{}for _ in range(d[0])]
    for i,j,h,v in entries(T,d):acc(A[i],j,f.mul(v,mask[h]),f)
    return A
def flat_ranks(T,d,f):
    a,b,c=d;X=[{}for _ in range(a)];Y=[{}for _ in range(b)];Z=[{}for _ in range(c)]
    for i,j,h,v in entries(T,d):X[i][j*c+h]=v;Y[j][i*c+h]=v;Z[h][i*b+j]=v
    return tuple(rank(M,f)for M in (X,Y,Z))
def check(T,d,terms,f):
    if any(tuple(map(len,t))!=tuple(d)or any(type(v)is not int or not 0<=v<f.q for V in t for v in V)for t in terms):return False
    out={}
    for t in terms:
        for (i,a),(j,b),(h,c) in product(*[[(i,v)for i,v in enumerate(u)if v]for u in t]):
            acc(out,(i*d[1]+j)*d[2]+h,f.mul(f.mul(a,b),c),f)
    return all(T[i]==v for i,v in out.items())and len(out)==sum(v!=0 for v in T)
def pad(T,d,terms,s,core,axis,K):
    D=tuple(a+b for a,b in zip(d,s));N=D[0]*D[1]*D[2]
    A=bytearray(N)if K.q<=256 else [0]*N
    for i,j,h,v in entries(T,d):A[(i*D[1]+j)*D[2]+h]=v
    for t in core:
        for i,j,h in product(*[[i for i,v in enumerate(u)if v]for u in t]):
            A[((d[0]+i)*D[1]+d[1]+j)*D[2]+d[2]+h]=1
    out=[tuple(v+(0,)*s[j]for j,v in enumerate(t))for t in terms]
    out.extend(tuple((0,)*d[j]+v for j,v in enumerate(t))for t in core)
    return P.Sum(D,A,out,axis,len(core),tuple(d),tuple(s))
def reverse(Pad,terms,f):
    ax=Pad.axis;d=Pad.old;s=Pad.core;piv={};selected=set()
    def reduce(t):
        a=dict((i,v)for i,v in enumerate(t[ax][d[ax]:])if v)
        b=dict((i,v)for i,v in enumerate(t[ax][:d[ax]])if v)
        for j,(u,v) in sorted(piv.items()):
            if j in a:
                z=a[j];a=row_sub(a,u,z,f);b=row_sub(b,v,z,f)
        return a,b
    for i,t in enumerate(terms):
        a,b=reduce(t)
        if not a:continue
        j=min(a);z=f.inv(a[j]);piv[j]=({i:f.mul(v,z)for i,v in a.items()},{i:f.mul(v,z)for i,v in b.items()});selected.add(i)
        if len(piv)==Pad.q:break
    assert len(piv)==Pad.q==s[ax]
    out=[]
    for i,t in enumerate(terms):
        a,b=reduce(t);assert not a
        if i in selected:assert not b;continue
        out.append(tuple(tuple(b.get(i,0)for i in range(d[j]))if j==ax else v[:d[j]]for j,v in enumerate(t)))
    return out

@dataclass
class Data:
    K:object
    E:object
    D:object
    R:object
    P0:object
    P1:object
    mask:tuple
    power:int

def build(raw,K,power=1):
    E=Extension(K);D=DAG(raw,K,E);R0=S.compile_system(D.eqs,K);n0,_,s0=R0.dim;m=n0//3;delta=R0.k-n0
    assert s0>n0 and delta>=2*m
    s=D.eval([0]*D.n,K.q,E)
    assert all(S.eval_eq(e,s,E)for e in D.eqs)
    w=R0.witness(s,E);assert R0.check_witness(w,E)
    shp,terms,ax=P.eq_core(n0,s0)
    P0=pad(R0.T,R0.dim,P.unpack(w,R0.dim),shp,terms,ax,K)
    extra=max(1,delta**power-P0.d[0]);shp,terms,ax=P.diag_core(extra)
    P1=pad(P0.T,P0.d,P0.terms,shp,terms,ax,K)
    anti=D.anti()
    v={j:K.add(anti[x],1)for x,j in R0.central.items()}
    v.update({j:anti[x]for j,x in R0.copies.items()})
    assert all(not S.eval_eq(e,v,K)for e in R0.normalized)
    for j,i in R0.auxiliaries:v[j]=K.neg(v[i])
    n=P1.d[0];mask=tuple(v[i] if i<s0-1 else 1 for i in range(n))
    A=contraction(P1.T,P1.d,mask,K)
    assert rank(A,K)==n
    return Data(K,E,D,R0,P0,P1,mask,power)

def metadata(data):
    n=data.P1.d[0];k=len(data.P1.terms);m=data.R.dim[0]//3;s0=data.R.dim[2]
    return n,k,m,s0,data.P1.T,data.mask,P.pack(data.P1.terms)
def guard(z,K,E,p):
    n,k,m,s0,T,mask,w=z
    if not (m>=1 and s0>3*m and n>=s0+1 and k-n>=2*m and (k-n)**p<=n):return False
    if len(T)!=n**3 or len(mask)!=n or len(w)!=k*3*n:return False
    if any(type(x)is not int or not 0<=x<K.q for x in T)or any(type(x)is not int or not 0<=x<K.q for x in mask)or any(type(x)is not int or not 0<=x<E.q for x in w):return False
    old=3*m;side=s0+1
    for i in range(old,side):
        if T[(i*n+i)*n+s0]!=1:return False
    for i in range(side,n):
        if T[(i*n+i)*n+i]!=1:return False
    for i,j,h,v in entries(T,(n,n,n)):
        if i<old and j<old and h<s0:continue
        if i==j and old<=i<side and h==s0:continue
        if i==j==h and side<=i<n:continue
        return False
    piv=[i for i in range(old)if i%3!=2]
    for i,j in product(piv,repeat=2):
        row=T[(i*n+j)*n:(i*n+j)*n+s0]
        if any(row[:-1])or row[-1]!=int(i==j):return False
    if flat_ranks(T,(n,n,n),K)!=(n,n,n):return False
    return rank(contraction(T,(n,n,n),mask,K),K)==n and check(T,(n,n,n),P.unpack(w,(n,n,n)),E)
def packet(z,K,E):
    n,k,m,s0,T,mask,w=z
    return W.mark(W.frame([W.nb(n),(1,)*k,W.nb(m),W.nb(s0),W.bits(T,K.bits),W.bits(mask,K.bits),W.bits(w,E.bits)]))
def decode(F,K,E,p):
    fs=W.parseframes(W.unmark(F),7)
    if fs is None:return None
    n,m,s0=(W.ni(fs[i])for i in (0,2,3));k=len(fs[1])
    if any(x is None for x in (n,m,s0))or not all(fs[1]):return None
    if not (m>=1 and s0>3*m and n>=s0+1 and k-n>=2*m and (k-n)**p<=n):return None
    if len(fs[4])!=K.bits*n**3 or len(fs[5])!=K.bits*n or len(fs[6])!=E.bits*k*3*n:return None
    return n,k,m,s0,W.vals(fs[4],K.bits),W.vals(fs[5],K.bits),W.vals(fs[6],E.bits)
def lift(raw,bits,data):
    K=data.K;R0=data.R
    if not R.N.raw_verify(raw,bits):return ()
    s=data.D.eval(bits,0,K);w=R0.witness(s,K);ts=P.unpack(w,R0.dim)
    shp,terms,ax=P.eq_core(R0.dim[0],R0.dim[2]);ts=pad(R0.T,R0.dim,ts,shp,terms,ax,K).terms
    shp,terms,ax=P.diag_core(data.P1.d[0]-data.P0.d[0])
    return W.mark(W.bits(P.pack(pad(data.P0.T,data.P0.d,ts,shp,terms,ax,K).terms),K.bits))
def project(raw,w,data):
    K=data.K;R0=data.R;P1=data.P1;k=len(P1.terms);n=P1.d[0]
    v=W.unmark(w)
    if v is None or len(v)!=3*k*n*K.bits:return ()
    ts=P.unpack(W.vals(v,K.bits),P1.d)
    if not check(P1.T,P1.d,ts,K):return ()
    u=reverse(P1,ts,K);v=reverse(data.P0,u,K);s=S.extract_solution(R0,P.pack(v),K)
    out=tuple(s[i]for i in range(data.D.n));assert R.N.raw_verify(raw,out)
    return W.mark(out)

def rank_reduce(z,K,E,p):
    if not guard(z,K,E,p):return None
    n,k,m,s0,T,mask,w=z
    return R.Reduction(T,(n,n,n),k,K)

def verify(F,w,K,p):
    E=Extension(K);z=decode(F,K,E,p);v=W.unmark(w)
    if z is None or v is None or not guard(z,K,E,p):return False
    n,k,m,s0,T,mask,we=z
    if len(v)!=K.bits*k*3*n:return False
    return check(T,(n,n,n),P.unpack(W.vals(v,K.bits),(n,n,n)),K)
def sat_map(F,K,p):
    raw=W.unmark(F)
    try:
        if raw is None:raise ValueError
        S.parse_raw(raw)
    except ValueError:raw=tuple(R.N.encode_formula([[]]))
    data=build(raw,K,p);return packet(metadata(data),K,data.E)
def sat_up(F,w,K,p):
    raw=W.unmark(F);bits=W.unmark(w)
    if raw is None or bits is None or not R.N.raw_verify(raw,bits):return ()
    data=build(raw,K,p);return lift(raw,bits,data)
def sat_down(F,w,K,p):
    raw=W.unmark(F)
    try:
        if raw is None:raise ValueError
        S.parse_raw(raw)
    except ValueError:return ()
    data=build(raw,K,p)
    return project(raw,w,data)
def rank_map(F,K,p):
    E=Extension(K);z=decode(F,K,E,p);r=None if z is None else rank_reduce(z,K,E,p)
    return W.mark(r.raw if r is not None else R.N.encode_formula([[]]))
def rank_up(F,w,K,p):
    if not verify(F,w,K,p):return ()
    E=Extension(K);r=rank_reduce(decode(F,K,E,p),K,E,p)
    return W.mark(r.up(W.vals(W.unmark(w),K.bits)))
def rank_down(F,v,K,p):
    E=Extension(K);z=decode(F,K,E,p);w=W.unmark(v)
    if z is None or w is None:return ()
    r=rank_reduce(z,K,E,p)
    if r is None:return ()
    a=r.down(w)
    return W.mark(W.bits(a,K.bits))if a is not None else ()
