"""Syntactic GF(2) projection compiler and lazy affine-syndrome receipt.
Actual marked raw CNF, no catalogue supplied to teacher; oracle only audits.
"""
from pathlib import Path
import importlib.util,sys,itertools,random,math
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1867)
stats=dict(fixtures=0,rawbits=0,signatures=0,discoveries=0,solves=0,joins=0,lifts=0,largest_cut=0,max_scope=0,max_code=0,arbitrary_mask_checks=0)
def add(B,x):
    while x:
        p=x.bit_length()-1
        if p in B:x^=B[p]
        else:B[p]=x;return True
    return False
def basis(xs):
    B={}
    for x in xs:add(B,x)
    return B
def member(B,x):
    while x:
        p=x.bit_length()-1
        if p not in B:return False
        x^=B[p]
    return True
def affine(A,n):
    # augmented RHS at bit n; pivot on highest nonconstant bit
    B={}
    for x,b in A:
        while x:
            p=x.bit_length()-1
            if p in B:y,c=B[p];x^=y;b^=c
            else:B[p]=x,b;break
        else:
            if b:return None
    def subst(seed,hom):
        for p,(x,b) in sorted(B.items()):
            if ((x&seed).bit_count()&1) != (0 if hom else b):seed^=1<<p
        return seed
    return subst(0,False),[subst(1<<j,True) for j in range(n) if j not in B]
def proj(x,sc):return sum(((x>>j)&1)<<k for k,j in enumerate(sc))
def decode(code,origin,B):
    for j,v in enumerate(B):
        if code>>j&1:origin^=v
    return origin
def encode(row,origin,B):
    x=row^origin;z=0
    for j,v in reversed(list(enumerate(B))):
        if x>>(v.bit_length()-1)&1:x^=v;z|=1<<j
    assert x==0
    return z
def clauses_for(sc,b):
    return tuple(tuple((v,1-c) for v,c in zip(sc,row))
                 for row in itertools.product((0,1),repeat=len(sc)) if sum(row)%2!=b)
def bits(x,n):return tuple((x>>j)&1 for j in range(n))
def fixture(m,noise,twist):
    # Clique incidence scopes. Each edge carries a repeated copy of one
    #  shared mode plus noise constrained to zero only by one endpoint.
    # Actual arbitrary private conjuncts may replace the fixture's 3-bit XORs.
    edges=list(itertools.combinations(range(m),2));sc=[[] for _ in range(m)]
    ps=[[] for _ in range(m)];groups=[];N=len(edges)*(noise+1);priv=[]
    for k,(i,j) in enumerate(edges):
        v=k*(noise+1)
        for t in range(noise+1):sc[i].append(v+t);sc[j].append(v+t)
        for t in range(1,noise+1):
            cs=clauses_for((v+t,),0);groups.append((i,(v+t,),0,cs));ps[i].extend(cs)
            ps[j].append(((v+t,0),(v+t,1)))
    for i in range(m):
        sc[i]=tuple(sc[i]);vs=sc[i][::noise+1]
        for v in vs[1:]:
            rhs=twist[vs[0]//(noise+1)]^twist[v//(noise+1)]
            cs=clauses_for((vs[0],v),rhs);groups.append((i,(vs[0],v),rhs,cs));ps[i].extend(cs)
        x,y,z=range(N+3*i,N+3*i+3);priv.append((x,y,z))
        # private output linked to common mode; extra free witness bit.
        for c in clauses_for((vs[0],x),0)+clauses_for((x,y,z),0):ps[i].append(c)
    F=a.encode(tuple(c for f in ps for c in f));assert a.parse(F)==tuple(c for f in ps for c in f)
    # Actual structural check: every declared XOR truth-table group is present.
    for i,vs,b,C in groups:
        assert set(vs)<=set(sc[i]) and len(vs)<=3 and len(vs)==len(set(vs))
        assert C==clauses_for(vs,b) and all(c in ps[i] for c in C)
    A=[(sum(1<<v for v in vs),b) for _,vs,b,_ in groups]
    origin,ker=affine(A,N)
    os=[proj(origin,s) for s in sc]
    bs=[tuple(v for _,v in sorted(basis(proj(k,s) for k in ker).items())) for s in sc]
    ds=list(map(len,bs));assert ds==[1]*m
    # Compressed column blocks for duplicate occurrence equalities and
    # all verified affine equations, with one owner for every raw coordinate.
    occ={v:[(i,s.index(v)) for i,s in enumerate(sc) if v in s] for v in range(N)}
    eq=[]
    for v,ls in occ.items():
        for l in ls[1:]:eq.append((tuple([ls[0],l]),0))
    for mask,b in A:
        eq.append((tuple(occ[v][0] for v in range(N) if mask>>v&1),b))
    target=0;cols=[[0]*d for d in ds]
    for r,(terms,b) in enumerate(eq):
        for i,j in terms:
            b^=(os[i]>>j)&1
            for k,v in enumerate(bs[i]):cols[i][k]^=((v>>j)&1)<<r
        target|=b<<r
    assert target==0
    def synd(i,z):return decode(z,0,cols[i])
    def span(S):return basis(v for i in S for v in cols[i])
    def tree(S):
        S=tuple(S)
        if len(S)==1:return (S,None,None)
        p=len(S)//2;return (S,tree(S[:p]),tree(S[p:]))
    T=tree(range(m));allS=set(range(m));rootrank=len(span(allS));cut={}
    def schedule(t):
        S,L,R=t;out=span(allS-set(S));inside=span(S)
        lam=len(inside)+len(out)-rootrank
        cap=1<<lam;cut[S]=out,cap
        stats['largest_cut']=max(stats['largest_cut'],lam)
        if L:schedule(L);schedule(R)
    schedule(T)
    # Exact cap check independent of actual SAT status, no enumeration needed.
    assert max(c for _,c in cut.values())<=2
    sk=Ed25519PrivateKey.generate();pk=sk.public_key()
    def sign(G):
        nonce=rng.randbytes(24);msg=bytes(G)+nonce;sig=sk.sign(msg)
        pk.verify(sig,msg);stats['signatures']+=1
    D=[set() for _ in sc];G={};P={}
    raw_clause=a.parse(F); cache={}
    def overflow(i):
        k=(i,tuple(sorted(D[i])))
        if k in cache:return cache[k]
        cache[k]=a.encode(raw_clause+tuple(tuple((v,1-b) for v,b in zip(sc[i],bits(decode(c,os[i],bs[i]),len(sc[i])))) for c in sorted(D[i])))
        return cache[k]
    def restrict(i,z):
        row=dict(zip(sc[i],bits(decode(z,os[i],bs[i]),len(sc[i]))))
        imap={v:j for j,v in enumerate(priv[i])}
        return a.encode(tuple(tuple((imap[v],b) for v,b in c if v not in row) for c in ps[i] if not any(v in row and row[v]==b for v,b in c)))
    def join(t):
        S,L,R=t;out,cap=cut[S];res={}
        if not L:
            i=S[0]
            for z in sorted(D[i]):
                if (i,z) in P:
                    y=synd(i,z)
                    if member(out,target^y):res.setdefault(y,{i:z})
        else:
            X=join(L);Y=join(R)
            for x,xx in X.items():
                for y,yy in Y.items():
                    q=x^y
                    if member(out,target^q):res.setdefault(q,{**xx,**yy})
        assert len(res)<=cap
        stats['joins']+=1
        return res
    def witness(mode):
        w=[0]*(N+3*m)
        for k,t in enumerate(twist):w[k*(noise+1)]=mode^t
        for i,(x,y,z) in enumerate(priv):
            w[x]=w[sc[i][0]];w[y]=rng.randrange(2);w[z]=w[x]^w[y]
        W=a.mark(w);assert a.verify(F,W);return W
    def lift(rows):
        w=[None]*(N+3*m)
        for i,z in rows.items():
            for v,b in zip(sc[i],bits(decode(z,os[i],bs[i]),len(sc[i]))):
                assert w[v] is None or w[v]==b;w[v]=b
            for v,b in zip(priv[i],a.unmark(P[i,z])):w[v]=b
        assert None not in w and a.verify(F,a.mark(w))
    sign(F);fuel=4*m
    while True:
        J=join(T)
        if target in J:lift(J[target]);stats['lifts']+=1;break
        E=[overflow(i) for i in range(m)]
        for f in E:sign(f)
        for key,g in G.items():
            if key not in P:sign(g)
        W=witness(rng.randrange(2));aW=sum(v<<j for j,v in enumerate(a.unmark(W)))
        codes=[encode(proj(aW,s),o,B) for s,o,B in zip(sc,os,bs)]
        missing=[i for i,z in enumerate(codes) if z not in D[i]]
        openrows=[(i,z) for i,z in enumerate(codes) if z in D[i] and (i,z) not in P]
        assert missing or openrows
        if missing and (not openrows or rng.randrange(2)==0):
            i=rng.choice(missing);z=codes[i];assert a.verify(E[i],W)
            D[i].add(z);G[i,z]=restrict(i,z);assert not a.verify(overflow(i),W)
            stats['discoveries']+=1
        else:
            i,z=rng.choice(openrows);w=a.mark(tuple(W[v] for v in priv[i]));assert a.verify(G[i,z],w)
            # This fixture has cheap canonical local positive reconstruction.
            b=bits(decode(z,os[i],bs[i]),len(sc[i]))[0];P[i,z]=a.mark((b,0,b))
            assert a.verify(G[i,z],P[i,z]);stats['solves']+=1
        del W,aW,E,codes
        fuel-=1;assert fuel==4*m-sum(map(len,D))-len(P) and fuel>=0
    # Independent audit after the lazy teacher has terminated. The masks below
    # are synthetic availability tests, never used to drive the owner.
    if m<=8:
        for _ in range(40):
            D=[{z for z in range(2) if rng.randrange(2)} for i in range(m)]
            P={(i,z):None for i,rows in enumerate(D) for z in rows}
            brute=False
            for choice in itertools.product(*[sorted(rows) for rows in D]):
                q=0
                for i,z in enumerate(choice):q^=synd(i,z)
                brute|=q==target
            assert (target in join(T))==brute
            stats['arbitrary_mask_checks']+=1
    stats['fixtures']+=1;stats['rawbits']+=len(F)
    stats['max_scope']=max(stats['max_scope'],max(map(len,sc)))
    stats['max_code']=max(stats['max_code'],max(ds))
for m,noise in [(4,2),(5,3),(6,4),(8,3),(10,2),(12,2)]:
    fixture(m,noise,[rng.randrange(2) for _ in range(math.comb(m,2))])
    print(f"passed {m=} {noise=}",flush=True)
print(stats)
