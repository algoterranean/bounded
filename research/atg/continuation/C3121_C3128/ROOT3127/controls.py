"""Actual native F2 IPS circuit transport under invertible tensor basis changes.
This manipulates an existing paid packet; no PIT or certificate search."""
from pathlib import Path
from itertools import product
from random import Random
import sys,contextlib,io,types
base=Path(__file__).resolve().parents[2]
rootfile=base/'C3057_C3064/ROOT3063/controls.py'
R=types.SimpleNamespace()
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(rootfile.read_text().split('cases=[')[0],str(rootfile),'exec'),
         (D0:={'__file__':str(rootfile)}))
R=types.SimpleNamespace(**D0);P=R.P
# Exactly the historical nested packet framing, using one buffer/cursor.
# Compare with old encoder and decoder before large DAG tests.
oldenc,olddec=P.enc,P.dec
def fastenc(ws):
    out=[]
    for w in ws:out.extend([1]*len(w));out.append(0);out.extend(w)
    out.extend([1]*(len(ws)+1));return tuple(out)
def fastdec(w):
    i=0;j=len(w);out=[]
    while not (j-i==1 and w[i]==1):
        if i>=j or not w[j-1]:return None
        j-=1;k=i
        while k<j and w[k]:k+=1
        if k==j:return None
        n=k-i;i=k+1
        if i+n>j:return None
        out.append(tuple(w[i:i+n]));i+=n
    return out
for k in range(8):
    for w in product((0,1),repeat=k):
        assert fastdec(w)==olddec(w)
        fields=[w,(),w[::-1]]
        assert fastenc(fields)==oldenc(fields)
P.enc=fastenc;P.dec=fastdec
print('exact native framing controls',sum(2**i for i in range(8)),flush=True)
dagsource=(base/'C3097_C3104/Z3099/diagonal.py').read_text()
d={ 'R':R }
exec(compile(dagsource[dagsource.index('class DAG:'):dagsource.index('# Independent small determinant')],'Berkowitz3099','exec'),d)
DAG=d['DAG'];diag_cert=d['diag_cert'];rng=Random(3127)
def inv(M):
    n=len(M)
    if not n or any(len(row)!=n or any(x not in (0,1) for x in row) for row in M):return None
    A=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(M)]
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:return None
        A[i],A[j]=A[j],A[i]
        for j in range(n):
            if j!=i and A[j][i]:A[j]=[x^y for x,y in zip(A[j],A[i])]
    return tuple(tuple(row[n:]) for row in A)
def matmul(A,B):
    return tuple(tuple(R.sumxor(A[i][k]&B[k][j] for k in range(len(B))) for j in range(len(B[0]))) for i in range(len(A)))
def random_gl(n):
    while True:
        M=tuple(tuple(rng.randrange(2) for _ in range(n)) for _ in range(n))
        V=inv(M)
        if V is not None and (n==1 or any(sum(r)>1 for r in M)):
            I=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
            assert matmul(M,V)==I==matmul(V,M);return M,V
def action(T,d,M,zero=0,add=lambda a,b:a^b):
    """Separable tensor coordinate transform using the original dense order."""
    cur=list(T);idx=list(product(*(range(v) for v in d)))
    locate={q:i for i,q in enumerate(idx)}
    for ax,U in enumerate(M):
        nxt=[]
        for q in idx:
            r=zero
            for j,v in enumerate(U[q[ax]]):
                if v:r=add(r,cur[locate[q[:ax]+(j,)+q[ax+1:]]])
            nxt.append(r)
        cur=nxt
    return cur
def vector_action(X,d,k,M,zero=0,add=lambda a,b:a^b):
    L=sum(d);out=[]
    for l in range(k):
        j=l*L
        for n,U in zip(d,M):
            for row in U:
                a=zero
                for z,v in enumerate(row):
                    if v:a=add(a,X[j+z])
                out.append(a)
            j+=n
    return out
def packet_of(G,m=None):
    D=max(1,3*R.syn_degree(G));m=max(4,(D+1).bit_length()+3) if m is None else m
    assert m>=(D+1).bit_length()+3
    f=P.getirr(m);return P.enc([P.code(G),P.bits(f,m+1)])
def parse_packet(pkt,d,k):
    N=d[0]*d[1]*d[2];n=k*sum(d)
    pair=P.dec(pkt)
    if pair is None or len(pair)!=2:return None
    G=P.parser(pair[0],2*n+N)
    f=P.val(pair[1]);m=len(pair[1])-1
    if G is None or m<1 or not P.irr(f,m):return None
    if m<(max(1,3*R.syn_degree(G))+1).bit_length()+3:return None
    return G,f,m,pair[1]
def pullback(d,k,M,pkt):
    """Transport source cert for M T to cert for T, checking grid and syntax.
    Each original gate copied once; common linear substitutions built once."""
    if len(M)!=3 or any(len(U)!=n or inv(U) is None for U,n in zip(M,d)):return None
    p=parse_packet(pkt,d,k)
    if p is None:return None
    G,f,m,field=p;N=d[0]*d[1]*d[2];n=k*sum(d)
    C=DAG(2*n+N);X=C.X
    S=vector_action(X[:n],d,k,M,C.z,C.add)
    S+=action(X[n:n+N],d,M,C.z,C.add)
    S+=vector_action(X[n+N:],d,k,M,C.z,C.add)
    D=[]
    for op,i,j in G:
        if op==0:v=C.z
        elif op==1:v=C.o
        elif op==2:v=S[i]
        elif op==3:v=C.add(D[i],D[j])
        else:v=C.mul(D[i],D[j])
        D.append(v)
    # Exact old packet convention output is last gate, even constant/input.
    C.add(D[-1],C.z)
    assert len(C.G)<=N+2*n+2+2*k*sum(a*a for a in d)+N*sum(d)+len(G)+1
    assert R.syn_degree(C.G)<=R.syn_degree(G)
    result=P.enc([P.code(C.G),field])
    pp=parse_packet(result,d,k);assert pp is not None and pp[1:]==p[1:]
    return result
def split_eq(T,d,k,x,f):
    n,mon=R.dims_eq(d,k);p=R.eval_p(T,mon,x,f);N=len(T)
    return p[:N],p[N:]
def check_pair(T,d,k,M,pkt,checks=8):
    T1=tuple(action(T,d,M));cert=parse_packet(pkt,d,k);assert cert
    G,f,m,_=cert;n=k*sum(d);N=len(T)
    p=pullback(d,k,M,pkt);assert p
    H=parse_packet(p,d,k)[0]
    back=pullback(d,k,tuple(inv(U) for U in M),p);assert back
    H2=parse_packet(back,d,k)[0]
    cnt=0
    for _ in range(checks):
        x=[rng.getrandbits(m) for j in range(n)];x1=vector_action(x,d,k,M)
        e,z=split_eq(T,d,k,x,f);e1,z1=split_eq(T1,d,k,x1,f)
        assert e1==action(e,d,M)
        assert z1==vector_action(z,d,k,M)
        zeros=[0]*(N+n)
        assert P.evalg(G,x1+zeros,f)==P.evalg(H,x+zeros,f)==P.evalg(H2,x1+zeros,f)==0
        assert P.evalg(G,x1+e1+z1,f)==P.evalg(H,x+e+z,f)==P.evalg(H2,x1+e1+z1,f)==1
        # Actual all-placeholder substitution on arbitrary independent Y,Z
        Y=[rng.getrandbits(m) for i in range(N)];Z=[rng.getrandbits(m) for i in range(n)]
        assert P.evalg(H,x+Y+Z,f)==P.evalg(G,x1+action(Y,d,M)+vector_action(Z,d,k,M),f)
        cnt+=1
    # Source false proof remains false under zero-placeholder mutation.
    bad=G+[(1,0,0),(3,len(G)-1,len(G))]
    b=pullback(d,k,M,P.enc([P.code(bad),cert[3]]));assert b
    assert P.evalg(parse_packet(b,d,k)[0],[0]*(2*n+N),f)==1
    return T1,p,back,cnt
# Exact symbolic monomial GF2 checker on selected small source and transported
# circuits; all-point equality is not inferred from sampled field controls.
one=frozenset([()]);zero=frozenset()
def pa(A,B):return A^B
def pm(A,B):
    out=set()
    for a in A:
        for b in B:
            c=tuple(sorted(a+b))
            if c in out:out.remove(c)
            else:out.add(c)
    return frozenset(out)
def peval(G,x):
    out=[]
    for op,i,j in G:
        out.append(zero if op==0 else one if op==1 else x[i] if op==2 else pa(out[i],out[j]) if op==3 else pm(out[i],out[j]))
    return out[-1]
def psys(T,d,k,x):
    n,mon=R.dims_eq(d,k);p=[]
    for v,ts in zip(T,mon):
        y=one if v else zero
        for a,b,c in ts:y=pa(y,pm(pm(x[a],x[b]),x[c]))
        p.append(y)
    return p+[pa(pm(z,z),z) for z in x]
def formal_small(T,d,k,pkt):
    n=k*sum(d);G=parse_packet(pkt,d,k)[0];x=[frozenset([(i,)]) for i in range(n)]
    assert peval(G,x+[zero]*(len(T)+n))==zero
    assert peval(G,x+psys(T,d,k,x))==one
    return 2

cnt=syms=malformed=positive=0;maxbits=0
# General Boolean IPS (uses actual Z Boolean axioms) and dense diagonal
# rank lower bound with modes all nontrivial, plus rank-zero case.
for d,k,T,kind in [
    ((2,2,2),1,tuple(int(i==j==h) for i,j,h in product(range(2),repeat=3)),'boolean'),
    ((1,2,2),1,(1,0,0,1),'boolean'),
    ((3,3,3),2,tuple(int(i==j==h) for i,j,h in product(range(3),repeat=3)),'det'),
    ((2,2,2),0,(1,0,0,0,0,0,0,0),'boolean')]:
    n,mon=R.dims_eq(d,k);N=len(T)
    # Build source proof for original T, then push to T1 using inverse basis.
    G=R.cert(T,mon,n)[0] if kind=='boolean' else diag_cert(d[0],k)[2]
    src=packet_of(G)
    M=tuple(random_gl(a)[0] for a in d);I=tuple(inv(U) for U in M)
    T1=tuple(action(T,d,M));p1=pullback(d,k,I,src);assert p1
    _,p2,back,cc=check_pair(T,d,k,M,p1,12);cnt+=cc
    for p in (src,p1,p2,back):maxbits=max(maxbits,len(p))
    if kind=='boolean' and (n<=5):
        syms+=formal_small(T,d,k,src)+formal_small(T1,d,k,p1)+formal_small(T,d,k,p2)
    # Positive instance witness transport through exact inverse, not proof.
    for _ in range(20):
        x=[rng.randrange(2) for i in range(n)]
        S=tuple(R.sumxor(x[a]&x[b]&x[c] for a,b,c in ts) for ts in mon)
        s1=action(S,d,M);x1=vector_action(x,d,k,M)
        assert not any(R.evalbool(s1,mon,x1)) and vector_action(x1,d,k,I)==x
        assert action(s1,d,I)==list(S);positive+=1
    badM=list(M);badM[0]=tuple(tuple(0 for j in range(d[0])) for i in range(d[0]))
    assert pullback(d,k,badM,src) is None
    assert pullback(d,k,M,src[:-1]) is None;malformed+=2
    print('actual packet basis transport',d,k,kind,'gate counts',len(G),*(len(parse_packet(p,d,k)[0]) for p in (p1,p2,back)),'packet bits',len(src),len(p1),len(p2),flush=True)

# High syntactic degree proof is still handled with the SAME supplied field.
d=(2,2,2);k=1;T=tuple(int(i==j==h) for i,j,h in product(range(2),repeat=3))
n,mon=R.dims_eq(d,k);G=diag_cert(2,1)[2]
for _ in range(18):G.append((4,len(G)-1,len(G)-1))
P0=packet_of(G);M=tuple(random_gl(a)[0] for a in d);p1=pullback(d,k,tuple(inv(U) for U in M),P0)
_,p2,p3,cc=check_pair(T,d,k,M,p1,4);cnt+=cc
p=parse_packet(P0,d,k)
assert all(parse_packet(q,d,k)[1:]==p[1:] for q in (p1,p2,p3))
print('high-degree existing field reused',R.syn_degree(G),'field degree',p[2],'transport gates',len(parse_packet(p1,d,k)[0]),flush=True)
print('field identity/covariance/transport pairs',cnt,'exact formal monomial identities',syms,'Boolean positive witness inverse checks',positive,'bad inputs rejected',malformed,'max paid packet bits',maxbits)
