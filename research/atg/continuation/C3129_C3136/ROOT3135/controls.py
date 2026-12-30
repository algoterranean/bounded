"""Actual rectangular native IPS transport and exact tensor rank-core kernel."""
from pathlib import Path
from itertools import product
import contextlib,io,types
base=Path(__file__).resolve().parents[2]
prior=base/'C3121_C3128/ROOT3127/controls.py'
with contextlib.redirect_stdout(io.StringIO()):
    env={'__file__':str(prior)}
    exec(compile(prior.read_text().split('# General Boolean IPS')[0],str(prior),'exec'),env)
R=env['R'];P=env['P'];DAG=env['DAG'];inv=env['inv'];matmul=env['matmul'];random_gl=env['random_gl'];parse_packet=env['parse_packet'];rng=env['rng']
def size(d):
    return d[0]*d[1]*d[2]
def indexes(d):return list(product(*(range(v) for v in d)))
def rectangular(T,d,M,zero=0,add=lambda a,b:a^b):
    cur=list(T);curd=list(d)
    for ax,U in enumerate(M):
        nd=curd[:];nd[ax]=len(U)
        loc={q:i for i,q in enumerate(indexes(curd))}
        nxt=[]
        for q in indexes(nd):
            r=zero
            for j,v in enumerate(U[q[ax]]):
                if v:r=add(r,cur[loc[q[:ax]+(j,)+q[ax+1:]]])
            nxt.append(r)
        cur=nxt;curd=nd
    return cur
def rect_vectors(X,d,k,M,zero=0,add=lambda a,b:a^b):
    out=[];L=sum(d)
    for l in range(k):
        j=l*L
        for n,U in zip(d,M):
            for row in U:
                r=zero
                for z,v in enumerate(row):
                    if v:r=add(r,X[j+z])
                out.append(r)
            j+=n
    return out
def legal_maps(d,M):
    return len(M)==3 and all(len(U)>0 and all(len(row)==n and all(x in (0,1) for x in row) for row in U) for n,U in zip(d,M))
def pullback(d,k,M,pkt):
    """Packet for rectangular(M,T) and same k -> packet for T."""
    if not legal_maps(d,M):return None
    ds=tuple(len(U) for U in M)
    pp=parse_packet(pkt,ds,k)
    if pp is None:return None
    G,f,m,field=pp;n=k*sum(d);N=size(d)
    C=DAG(2*n+N);X=C.X
    S=rect_vectors(X[:n],d,k,M,C.z,C.add)
    S+=rectangular(X[n:n+N],d,M,C.z,C.add)
    S+=rect_vectors(X[n+N:],d,k,M,C.z,C.add)
    assert len(S)==2*k*sum(ds)+size(ds)
    D=[]
    for op,i,j in G:
        if op==0:v=C.z
        elif op==1:v=C.o
        elif op==2:v=S[i]
        elif op==3:v=C.add(D[i],D[j])
        else:v=C.mul(D[i],D[j])
        D.append(v)
    C.add(D[-1],C.z)
    cur=list(d);cost=0
    for i,n2 in enumerate(ds):
        cost+=cur[i]*n2*size(cur)//cur[i]
        cur[i]=n2
    assert len(C.G)<=len(G)+2*n+N+2*k*sum(a*b for a,b in zip(d,ds))+cost+3
    assert R.syn_degree(C.G)<=R.syn_degree(G)
    out=P.enc([P.code(C.G),field])
    assert parse_packet(out,d,k)[1:]==pp[1:]
    return out

def independent(vectors):
    """Independent original indices by exact GF2 pivot reduction."""
    piv={};ix=[]
    for i,v in enumerate(vectors):
        x=sum(int(t)<<j for j,t in enumerate(v))
        while x:
            p=x.bit_length()-1
            if p in piv:x^=piv[p]
            else:piv[p]=x;ix.append(i);break
    return ix

def flatten(T,d,axis):
    other=[i for i in range(3) if i!=axis]
    loc={q:i for i,q in enumerate(indexes(d))}
    out=[];indices=[]
    for i in range(d[axis]):
        qrow=[] 
        for s in product(*(range(d[a]) for a in other)):
            q=[0,0,0];q[axis]=i
            for j,x in zip(other,s):q[j]=x
            qrow.append(loc[tuple(q)])
        indices.append(qrow);out.append([T[j] for j in qrow])
    return out,indices

def basis_map(M):
    a=len(M);b=len(M[0]);J=independent(list(zip(*M)))
    r=len(J)
    if not r:return None
    E=tuple(tuple(row[j] for j in J) for row in M)
    I=independent(E);assert len(I)==r
    U0=tuple(E[i] for i in I);Uinv=inv(U0);assert Uinv
    Pj=tuple(tuple(int(j==i) for j in range(a)) for i in I)
    U=matmul(Uinv,Pj)
    assert matmul(U,E)==tuple(tuple(int(i==j) for j in range(r)) for i in range(r))
    assert matmul(E,matmul(U,M))==tuple(tuple(row) for row in M)
    return U,E,r

def compress(T,d):
    if not any(T):return None
    Pm=[];Em=[];dr=[]
    for ax in range(3):
        M,_=flatten(T,d,ax);P0,E,r=basis_map(M);Pm.append(P0);Em.append(E);dr.append(r)
    dc=tuple(dr);S=tuple(rectangular(T,d,Pm));assert tuple(rectangular(S,dc,Em))==tuple(T)
    assert all(len(independent(list(zip(*flatten(S,dc,i)[0]))))==dc[i] for i in range(3))
    return S,dc,tuple(Pm),tuple(Em)

def choose_field(G):
    D=max(1,3*R.syn_degree(G));m=max(4,(D+1).bit_length()+3)
    f=next((1<<m)|x for x in range(1,1<<m,2) if P.irr((1<<m)|x,m))
    return P.enc([P.code(G),P.bits(f,m+1)])

def flatten_cert(T,d,k):
    for ax in range(3):
        M,loc=flatten(T,d,ax)
        J=independent(list(zip(*M)))[:k+1]
        if len(J)<=k:continue
        I=independent([[row[j] for j in J] for row in M]);assert len(I)==k+1
        assert inv(tuple(tuple(M[i][j] for j in J) for i in I))
        n,mon=R.dims_eq(d,k);N=len(T);C=DAG(2*n+N);X=C.X
        ids=[[loc[i][j] for j in J] for i in I]
        B=[[C.sum(C.mul(C.mul(X[a],X[b]),X[c]) for a,b,c in mon[h]) for h in row] for row in ids]
        C.add(C.det([[C.add(v,X[n+h]) for v,h in zip(row,ix)] for row,ix in zip(B,ids)]),C.det(B))
        return choose_field(C.G)
    return None

def partition_core(T,d,k):
    """Exact ROOT3063 Boolean-indicator proof aggregated with multilinear
    Shannon tables. Return actual positive witness on discovered row."""
    n,mon=R.dims_eq(d,k);N=len(T);rows=[[] for _ in T]
    for u in range(1<<n):
        w=tuple((u>>i)&1 for i in range(n));p=R.evalbool(T,mon,w)
        if not any(p):return ('yes',w)
        rows[p.index(1)].append(u)
    C=DAG(2*n+N);X=C.X;cache={}
    def ind(mask,vs):
        key=mask,vs
        if key in cache:return cache[key]
        m=len(vs)
        if not mask:v=C.z
        elif mask==(1<<(1<<m))-1:v=C.o
        else:
            m0=m1=0
            for i in range(1<<(m-1)):
                m0|=((mask>>(2*i))&1)<<i
                m1|=((mask>>(2*i+1))&1)<<i
            a=ind(m0,vs[1:]);b=ind(m1,vs[1:])
            v=a if a==b else C.add(a,C.mul(X[vs[0]],C.add(a,b)))
        cache[key]=v
        return v
    allvars=tuple(range(n));out=C.z
    for i,us in enumerate(rows):
        if not us:continue
        I=ind(sum(1<<u for u in us),allvars)
        out=C.add(out,C.mul(I,X[n+i]))
        for a,b,c in mon[i]:
            for j,req,tail in ((a,(),(b,c)),(b,(a,),(c,)),(c,(a,b),())):
                mask=0
                for u in us:
                    if all((u>>r)&1 for r in req):
                        v=(u&((1<<j)-1))|((u>>(j+1))<<j)
                        mask^=1<<v
                coeff=ind(mask,tuple(h for h in allvars if h!=j))
                for t in tail:coeff=C.mul(coeff,X[t])
                out=C.add(out,C.mul(coeff,X[n+N+j]))
    C.add(out,C.z)
    assert R.syn_degree(C.G)<=n+2
    out=choose_field(C.G)
    assert parse_packet(out,d,k)
    return 'no',out

def pad(T,dc,d):
    E=[]
    for r,n in zip(dc,d):
        B=[[int(i==j) for j in range(r)] for i in range(r)]
        B.extend([[rng.randrange(2) for j in range(r)] for i in range(n-r)])
        rng.shuffle(B);E.append(tuple(tuple(row) for row in B))
    return tuple(rectangular(T,dc,E))

def test_packet(T,d,k,pkt,runs=8):
    n,mon=R.dims_eq(d,k);G,f,m,_=parse_packet(pkt,d,k)
    for _ in range(runs):
        x=[rng.getrandbits(m) for i in range(n)]
        assert P.evalg(G,x+[0]*(len(T)+n),f)==0
        assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
    return len(G),m

# W tensor rank3 at k=2, all ordinary mode ranks2. Padding into dense
# larger shape and exact Tucker core reconstructions, actual core IPS
# needs genuine Boolean axioms (not flatten-visible).
W=tuple(int(i+j+h==1) for i,j,h in product(range(2),repeat=3))
cnt=0;maxbits=0
for d in [(4,3,5),(8,7,6)]:
    T=pad(W,(2,2,2),d);S,dc,U,E=compress(T,d)
    assert dc==(2,2,2) and flatten_cert(T,d,2) is None
    kind,src=partition_core(S,dc,2);assert kind=='no'
    assert env['formal_small'](S,dc,2,src)==2
    big=pullback(d,2,U,src);assert big
    back=pullback(dc,2,E,big);assert back
    for Ddim,Q,T0 in ((dc,src,S),(d,big,T),(dc,back,S)):
        gates,m=test_packet(T0,Ddim,2,Q,5);cnt+=5;maxbits=max(maxbits,len(Q))
        print('actual kernel proof',Ddim,'core',dc,'gates',gates,'field',m,'bits',len(Q),flush=True)
    assert parse_packet(src,dc,2)[1:]==parse_packet(big,d,2)[1:]
    # Witness relation of positive tensors with the same actual mode maps
    # is exact for all represented core factor rows tested.
    nC,k=2*sum(dc),2
    for _ in range(12):
        x=[rng.randrange(2) for j in range(nC)]
        _,monC=R.dims_eq(dc,k);_,monB=R.dims_eq(d,k)
        S0=tuple(R.sumxor(x[a]&x[b]&x[c] for a,b,c in t) for t in monC)
        T0=rectangular(S0,dc,E)
        y=rect_vectors(x,dc,k,E)
        assert not any(R.evalbool(T0,monB,y))
        assert rect_vectors(y,d,k,U)==x
        assert rectangular(T0,d,U)==list(S0)
    bad=list(U);bad[0]=((1,),)
    assert pullback(d,k,bad,src) is None
    assert pullback(d,k,U,src[:-1]) is None

# Direct flatten-visible certificate path and explicit rank/zero branches.
d=(3,4,2);k=1;T=tuple(int(i==j==h) for i,j,h in indexes(d))
p=flatten_cert(T,d,k);assert p
g,m=test_packet(T,d,k,p,8);cnt+=8;maxbits=max(maxbits,len(p))
print('direct flatten branch gates',g,'bits',len(p),flush=True)
assert compress((0,)*size(d),d) is None
assert not any(R.evalbool((0,)*size(d),R.dims_eq(d,k)[1],(0,)*(k*sum(d))))
for d,k in [((3,4,2),1),((3,2,2),2)]:
    n,mon=R.dims_eq(d,k)
    for _ in range(8):
        x=[rng.randrange(2) for j in range(n)]
        T=tuple(R.sumxor(x[a]&x[b]&x[c] for a,b,c in t) for t in mon)
        assert flatten_cert(T,d,k) is None
        c=compress(T,d)
        if c is None:continue
        S,dc,U,E=c;assert max(dc)<=k
        kind,w=partition_core(S,dc,k);assert kind=='yes'
        assert not any(R.evalbool(T,mon,rect_vectors(w,dc,k,E)))
print('exact rectangular/core proof identities',cnt,'positive inverse controls',24,'random positive branches',16,'bad map/wire rejects',4,'exact symbolic core identities',4,'max paid bits',maxbits)
