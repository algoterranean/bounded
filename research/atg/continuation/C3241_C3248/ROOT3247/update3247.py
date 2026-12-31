"""Actual binary rank-one update confinement with extension descent and exact gap."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'C3233_C3240/ROOT3239'))
import descent as B
W,S,P,Q,N,ST=B.W,B.S,B.P,B.Q,B.N,B.ST
mul2,mul4=B.mul2,B.mul4

def dag(raw):
    F=S.Raw.parse_raw(tuple(raw)+(1,))
    n=max((abs(l)for c in F for l in c),default=0)
    # Extra gate-input y: force y=1 so the canonical all-zero input
    # always fails exactly the final constraint.
    D=S.DAG(n+1);t=D.t;y=n
    h=D.gate('add',D.gate('add',D.gate('mul',t,t),t),D.one)
    def guard(x):
        z=D.gate('mul',x,D.one);D.eqs.append(('const',z,0,None))
    for x in range(n+1):
        guard(D.gate('mul',h,D.gate('add',D.gate('mul',x,x),x)))
    good=y
    for c in F:
        bad=D.one
        for l in sorted(c):
            x=abs(l)-1
            bad=D.gate('mul',bad,D.gate('add',D.one,x)if l>0 else x)
        good=D.gate('mul',good,D.gate('add',D.one,bad))
    # Only this final constraint can fail on canonical Boolean inputs.
    bad=D.gate('add',D.one,good)
    guard(D.gate('mul',h,bad))
    return n,D

def almost_witness(R,sigma):
    a,b,c=R.dim
    s={v:sigma[x]for x,v in R.central.items()}
    s.update({v:sigma[x]for v,x in R.copies.items()})
    failures=[j for j,e in enumerate(R.normalized)if not ST.eval_eq(e,s,mul2)]
    assert len(failures)==1
    ell=failures[0]
    assert R.normalized[ell][0]=='const' and R.normalized[ell][2]==0
    for i,source in R.auxiliaries:s[i]=s[source]
    terms=[]
    for i,(rs,cs) in enumerate(R.matrices):
        z=[0]*c;z[i]=1;z[-1]=s[i]
        terms.append((tuple(int(j in rs)for j in range(a)),tuple(int(j in cs)for j in range(b)),tuple(z)))
    for j,M0 in enumerate(R.blocks):
        M=[[s[v[1]]if isinstance(v,tuple)else v for v in row]for row in M0]
        residual=M[2][2]^mul2(M[2][0],M[0][2])^mul2(M[2][1],M[1][2])
        assert residual==int(j==ell)
        for l in range(2):
            x=[0]*a;y=[0]*b;z=[0]*c
            for i in range(3):x[3*j+i]=M[i][l]
            y[3*j+l]=1;y[3*j+2]=M[l][2];z[-1]=1
            terms.append((tuple(x),tuple(y),tuple(z)))
    cell=3*ell+2;U=bytearray(R.T);U[(cell*b+cell)*c+c-1]^=1
    assert len(terms)==R.k and P.check(U,R.dim,terms,mul2)
    return bytes(U),terms,cell

def packet(F,cell,terms):
    return W.mark(W.frame([F,W.nb(cell),P.pack(terms)]))

def decode(F,a):
    fs=W.parseframes(W.unmark(F),3)
    if fs is None:return None
    base,cell,terms=fs
    z=B.decode(base,a);i=W.ni(cell)
    if z is None or i is None:return None
    n,k,m,s0,T,mask,cp=z
    if not(i<3*m and i%3==2 and k==s0-1+2*m+n-3*m and len(terms)==3*n*k):return None
    return base,i,terms

def guard(F,a):
    v=decode(F,a)
    if v is None:return False
    base,i,w=v
    if not B.guard(base,a):return False
    n,k,m,s0,T,mask,cp=B.decode(base,a)
    U=bytearray(T);U[(i*n+i)*n+s0-1]^=1
    return P.check(U,(n,n,n),P.unpack(w,(n,n,n)),mul2)

def verify(F,w,a):
    return guard(F,a) and B.verify(decode(F,a)[0],w,a)

def build(raw,power):
    n0,D=dag(raw);R=ST.compile_system(D.eqs)
    sx=D.evaluate([0]*D.n,0,mul2);s4,ok=Q.evaluate(D,[0]*D.n,2,mul4);assert ok
    U,V,cell=almost_witness(R,sx)
    n=R.dim[0];s0=R.dim[2];m=n//3;delta=R.k-n;assert s0>n
    shape,core,axis=P.eq_core(n,s0)
    V0=P.pad(U,R.dim,V,shape,core,axis)
    W0=P.pad(R.T,R.dim,P.unpack(R.witness(s4,mul4),R.dim),shape,core,axis)
    sd,ct,ax=P.diag_core(max(1,delta**power-W0.d[0]))
    V1=P.pad(V0.T,V0.d,V0.terms,sd,ct,ax);W1=P.pad(W0.T,W0.d,W0.terms,sd,ct,ax)
    N1=W1.d[0]
    mut=bytearray(W1.T);mut[(cell*N1+cell)*N1+s0-1]^=1;assert mut==V1.T
    hs=Q.checked(D,R)+[s0]+list(range(W0.d[0],N1))
    mask=tuple(int(i in hs)for i in range(N1))
    base=B.packet(N1,len(W1.terms),m,s0,W1.T,mask,P.pack(W1.terms))
    F=packet(base,cell,V1.terms)
    return n0,D,R,W0,W1,F

def lift(raw,x,data):
    n0,D,R,W0,W1,F=data
    if len(x)!=n0 or not N.raw_verify(raw,x):return ()
    s,ok=Q.evaluate(D,tuple(x)+(1,),0,mul2);assert ok
    shape,core,axis=P.eq_core(R.dim[0],R.dim[2])
    V0=P.pad(R.T,R.dim,P.unpack(R.witness(s,mul2),R.dim),shape,core,axis)
    shape,core,axis=P.diag_core(W1.d[0]-V0.d[0])
    V1=P.pad(V0.T,V0.d,V0.terms,shape,core,axis)
    return W.mark(P.pack(V1.terms))

def project(raw,w,data,a):
    n0,D,R,W0,W1,F=data
    if not verify(F,w,a):return ()
    u,_=P.reverse(W1,P.unpack(W.unmark(w),W1.d),mul2,lambda _:1)
    v,_=P.reverse(W0,u,mul2,lambda _:1)
    sol=ST.extract_solution(R,P.pack(v),mul2,lambda _:1)
    x=tuple(sol[i]for i in range(n0));assert N.raw_verify(raw,x) and sol[n0]==1
    return W.mark(x)

def sat_map(F,a):
    raw=W.unmark(F)
    if raw is not None:
        try:S.Raw.parse_raw(tuple(raw)+(1,))
        except (ValueError,IndexError,AssertionError,TypeError):raw=None
    return build(raw if raw is not None else N.encode_formula([[]]),a)[-1]
def sat_up(F,w,a):
    raw=W.unmark(F);x=W.unmark(w)
    if raw is None or x is None or not N.raw_verify(raw,x):return ()
    return lift(raw,x,build(raw,a))
def sat_down(F,v,a):
    raw=W.unmark(F)
    if raw is None:return ()
    try:S.Raw.parse_raw(tuple(raw)+(1,))
    except (ValueError,IndexError,AssertionError,TypeError):return ()
    return project(raw,v,build(raw,a),a)
def rank_reduce(F,a):
    if not guard(F,a):return None
    return B.rank_reduce(decode(F,a)[0],a)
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
