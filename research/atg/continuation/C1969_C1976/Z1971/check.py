"""Actual raw SAT affine greedy merge and translation-period elimination."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1961_C1968/Z1963/check.py'
ns={'__file__':str(p),'__name__':'z1963_support'}
exec(p.read_text().split('for _ in range(95):')[0],ns)
a=ns['a'];make=ns['make'];basis=ns['basis'];intersection=ns['intersection'];repr_in=ns['repr_in'];dot=ns['dot'];sysval=ns['sysval'];cl=ns['cl']
rng=random.Random(1971)
S=dict(fixtures=0,steps=0,merges=0,singletons=0,period_rank=0,private_rank=0,
       old_rank=0,new_rank=0,forward=0,inverse=0,exhaustive=0,
       overcap_rescue=0,irreducible_pairs=0,rank_identity=0)
def null(rows,n):
    z=sysval(rows,[0]*len(rows),n);assert z is not None
    return tuple(sum(b<<j for j,b in enumerate(v)) for v in z[1])
def ev(c,B):return sum(dot(c,u)<<j for j,u in enumerate(B))
def restrict(B,z,I):return sum(dot(z,repr_in(B,u))<<j for j,u in enumerate(I))
def lin(B,z):
    x=0
    for j,u in enumerate(B):
        if z>>j&1:x^=u
    return x
def rem(B,x):
    for u in reversed(B):
        if x>>(u.bit_length()-1)&1:x^=u
    return x
def profile(fs,idx,g):
    U=basis(u for i in idx for u in fs[i][0])
    O=basis(u for i,(B,D) in enumerate(fs) if i not in idx for u in B)
    I=basis(lin(U,z) for z in range(1<<len(U)) if rem(O,lin(U,z))==0);rep={}
    for z in range(1<<len(U)):
        if all(restrict(U,z,fs[i][0]) in fs[i][1] for i in idx):
            rep.setdefault(restrict(U,z,I),z)
    D=set(rep)
    H=basis(h for h in range(1<<len(I)) if all((x^h) in D for x in D))
    J=basis(lin(I,u) for u in null(H,len(I)))
    E={restrict(I,z,J) for z in D}
    assert all((z in D)==(restrict(I,z,J) in E) for z in range(1<<len(I)))
    return U,O,I,J,E,rep
def normalize(F,k):
    desc=make(F)
    if desc is None:return None
    vs,o,K,g,C,forms=desc;fs=[]
    for C0 in C:
        U=basis(u for u,b in C0)
        assert len(U)<=k # D1962 width <=3, k>=3
        D={z for z in range(1<<len(U)) if any(dot(z,repr_in(U,u))==b for u,b in C0)}
        fs.append((U,D))
    old=basis(u for B,D in fs for u in B);stack=[]
    if any(not D for B,D in fs):return None
    while fs:
        chosen=None
        for i,(B,D) in enumerate(fs):
            out=profile(fs,(i,),g)
            if not out[4]:return None
            if len(out[3])<len(B) or not out[3]:
                chosen=((i,),out);break
        if chosen is None:
            for i,j in itertools.combinations(range(len(fs)),2):
                out=profile(fs,(i,j),g)
                if not out[4]:return None
                if len(out[3])<=k:
                    chosen=((i,j),out);break
        if chosen is None:break
        ids,(U,O,I,J,E,rep)=chosen
        oldR=basis(u for B,D in fs for u in B)
        fs=[f for i,f in enumerate(fs) if i not in ids]
        if J:fs.append((J,E))
        assert basis(u for B,D in fs for u in B)==O
        assert len(oldR)-len(O)==len(U)-len(I)
        stack.append((U,O,I,J,E,rep))
        S['rank_identity']+=1;S['private_rank']+=len(U)-len(I)
        S['period_rank']+=len(I)-len(J);S['steps']+=1
        S['singletons' if len(ids)==1 else 'merges']+=1
        S['overcap_rescue']+=int(len(I)>k>=len(J))
    R=basis(u for B,D in fs for u in B)
    for i,j in itertools.combinations(range(len(fs)),2):
        assert len(profile(fs,(i,j),g)[3])>k
        S['irreducible_pairs']+=1
    assert len(old)-len(R)==sum(len(U)-len(I) for U,O,I,J,E,rep in stack)
    # Explicit actual legal normalized raw formula with XOR gates and complete tables.
    n=len(R);C0=[];gates=[];memo={}
    def wire(u):
        nonlocal n
        if u in memo:return memo[u]
        m=repr_in(R,u);js=[i for i in range(len(R)) if m>>i&1];assert js
        x=js[0]
        for y in js[1:]:
            z=n;n+=1;C0.extend(cl((x,y,z),lambda w:sum(w)%2==0))
            gates.append((z,x,y));x=z
        memo[u]=x;return x
    for B,D in fs:
        ids=[wire(u) for u in B]
        for z in range(1<<len(B)):
            if z not in D:C0.append(tuple((x,1-((z>>j)&1)) for j,x in enumerate(ids)))
    C0.extend(((j,0),(j,1)) for j in range(len(R)))
    G=a.encode(tuple(C0))
    def encode(c):
        w=[dot(c,u) for u in R]+[0]*(n-len(R))
        for z,x,y in gates:w[z]=w[x]^w[y]
        return a.mark(w)
    def project(W):
        assert a.verify(F,W)
        rows=[sum(v[j]<<i for i,v in enumerate(K)) for j in range(len(vs))]
        z=sysval(rows,[W[v]^o[j] for j,v in enumerate(vs)],g);assert z is not None
        Z=encode(z[0]);assert a.verify(G,Z);S['forward']+=1;return Z
    def lift(Z):
        assert a.verify(G,Z)
        c=sysval(R,list(Z[:len(R)]),g)[0]
        for U,O,I,J,E,rep in reversed(stack):
            alpha=ev(c,I);assert alpha in rep and ev(c,J) in E
            z=rep[alpha]
            x=sysval(O+U,[dot(c,u) for u in O]+[(z>>j)&1 for j in range(len(U))],g)
            assert x is not None;c=x[0]
        w=[0]*a.width(a.parse(F))
        for j,v in enumerate(vs):w[v]=o[j]^sum(((c>>i)&1)*K[i][j] for i in range(g))%2
        W=a.mark(w);assert a.verify(F,W);S['inverse']+=1;return W
    S['fixtures']+=1;S['old_rank']+=len(old);S['new_rank']+=len(R)
    return G,R,encode,project,lift,g,fs,stack
def audit(F,k=3):
    N=normalize(F,k);n=a.width(a.parse(F));expected=set()
    for w in itertools.product((0,1),repeat=n):
        W=a.mark(w)
        if a.verify(F,W):
            assert N is not None
            expected.add(N[3](W))
    if N is None:return
    G,R,encode,proj,lift,g,fs,stack=N;got=set()
    for bits in itertools.product((0,1),repeat=len(R)):
        z=sysval(R,bits,g);assert z is not None
        Z=encode(z[0])
        if a.verify(G,Z):got.add(Z);lift(Z)
    assert got==expected;S['exhaustive']+=1
for _ in range(140):
    n=rng.randrange(1,7);C=[]
    for i in range(rng.randrange(1,13)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(n),rng.randrange(1,min(n,3)+1))))
    audit(a.encode(tuple(C)))
# Actual group with nontrivial parity stabilizer: forbids 000 and 110.
F=a.encode((((0,1),(1,1),(2,1)),((0,0),(1,0),(2,1)),
            ((0,1),(3,1)),((1,1),(4,1)),((2,1),(5,1))))
D=make(F);fs=[]
for C0 in D[4]:
    U=basis(u for u,b in C0)
    fs.append((U,{z for z in range(1<<len(U)) if any(dot(z,repr_in(U,u))==b for u,b in C0)}))
U,O,I,J,E,rep=profile(fs,(0,1),D[3]);assert len(I)==3 and len(J)==2 and len(E)==3
audit(F)
# Two independent overlapping parity-invariant relations with union dim four,
# true semantic interface only two. Candidate merge can pass after period shrink.
# Generic exact tables from actual clauses on independent original bits.
# Equal support with z=1 OR x xor y, conjunction all four false cases
# on scope xyz and xyw; add exterior each variable.
C=(((0,1),(1,1),(2,1)),((0,0),(1,0),(2,1)),
   ((0,1),(1,1),(3,1)),((0,0),(1,0),(3,1)),
   ((0,1),(4,1)),((1,1),(5,1)),((2,1),(4,0)),((3,1),(5,0)))
audit(a.encode(C))
# Disconnected two-clause chain eliminated even if clauses interleaved.
C=tuple(((i%8,1),((i+1)%8,0)) for i in (0,4,1,5,2,6,3,7))
audit(a.encode(C))

# Actual D1962 normalized marked hard-core candidates, with known planted
# witness and occurrence cap checked. Not computational hardness claims.
q=here.parents[1]/'C1961_C1968/D1962/normalize.py'
nd={'__file__':str(q),'__name__':'d1962_support'}
exec(q.read_text().split('rnd=random.Random(1962);')[0],nd)
for blocks in (1,2,3):
    n=7*blocks
    C=tuple(((7*b+i,0),(7*b+(i+1)%7,1),(7*b+(i+3)%7,1))
            for b in range(blocks) for i in range(7))
    F=a.encode(C);W=a.mark((1,)*n)
    assert a.verify(F,W)
    G,info=nd['normalize'](F);nd['shape'](G)
    assert info is not None
    z=nd['forward'](info,W);assert a.verify(G,z)
    M=normalize(G,3);assert M is not None
    y=M[3](z);z1=M[4](y);assert a.verify(F,nd['backward'](info,z1))
    print('actual bounded-occurrence source core',n,'raw vars',a.width(a.parse(G)),'rank',len(M[1]),'factors',len(M[6]))
assert S['irreducible_pairs']>0 and S['new_rank']>0
print(S)
