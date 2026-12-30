"""Actual light-subtree dual-profile elimination and raw witness transport.
GF2 finite controls; prime-power extension paper-level, no full wrapper compiler.
"""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1953_C1960/Z1955/check.py'
ns={'__file__':str(p),'__name__':'z1955_support'}
exec(p.read_text().split('for _ in range(70):')[0],ns)
a=ns['a'];make=ns['make'];basis=ns['basis'];intersection=ns['intersection'];repr_in=ns['repr_in'];lin=ns['lin'];dot=ns['dot'];affine=ns['affine']
rng=random.Random(1963)
S=dict(fixtures=0,old_raw_bits=0,new_raw_bits=0,old_words=0,new_words=0,
       eliminated_regions=0,eliminated_clauses=0,retained_rank=0,old_rank=0,
       transparent_regions=0,constrained_regions=0,empty_profiles=0,
       boundary_entries=0,glue_checks=0,forward_lifts=0,inverse_lifts=0,
       padding_invariant=0,attached_transparent=0,discarded_rank_identity=0)
def cl(ids,ok):
    return tuple(tuple((i,1-b) for i,b in zip(ids,x)) for x in itertools.product((0,1),repeat=len(ids)) if not ok(x))
def tree(ids):
    if len(ids)==1:return tuple(ids),None,None
    j=len(ids)//2;return tuple(ids),tree(ids[:j]),tree(ids[j:])
def component_tree(C):
    # Component-first decomposition on actual original raw variable scopes.
    left=set(range(len(C)));groups=[]
    while left:
        B={min(left)};V={v for i in B for v,s in C[i]}
        while True:
            K=B|{i for i in left if any(v in V for v,s in C[i])}
            if K==B:break
            B=K;V={v for i in B for v,s in C[i]}
        left-=B;groups.append(tree(sorted(B)))
    def join(Ts):
        if len(Ts)==1:return Ts[0]
        j=len(Ts)//2;L=join(Ts[:j]);R=join(Ts[j:]);return L[0]+R[0],L,R
    return join(groups)
def sysval(rows,rhs,n):
    z=affine([[(x>>j)&1 for j in range(n)] for x in rows],rhs,n,2)
    if z is None:return None
    x,K=z;return sum(b<<j for j,b in enumerate(x)),K
def normalize(F,cap,group=True):
    desc=make(F)
    if desc is None:return None
    vs,o,K,g,C,forms=desc
    if not C:return None
    U=[basis(v for v,b in cl0) for cl0 in C];Vall=basis(v for V in U for v in V)
    T=component_tree(a.parse(F)) if group else tree(tuple(range(len(C))))
    memo={}
    def info(t):
        ids,L,R=t;V=basis(v for i in ids for v in U[i]);O=basis(v for i in range(len(C)) if i not in ids for v in U[i])
        I=intersection(V,O,g);width=len(I)
        if L:width=max(width,info(L)[2],info(R)[2])
        memo[ids]=(V,I,width);return memo[ids]
    info(T)
    def selected(t):
        ids,L,R=t
        if memo[ids][2]<=cap:return [t]
        if not L:return []
        return selected(L)+selected(R)
    regions=selected(T);rm=set(i for t in regions for i in t[0]);keep=[i for i in range(len(C)) if i not in rm]
    def dp(t):
        ids,L,R=t;V,I,width=memo[ids];D={}
        assert width<=cap
        if not L:
            i=ids[0]
            bad=sysval([repr_in(V,u) for u,b in C[i]],[b^1 for u,b in C[i]],len(V))
            bad=None if bad is None else bad[0]
            for al in range(1<<len(I)):
                z,K0=sysval([repr_in(V,u) for u in I],[(al>>j)&1 for j in range(len(I))],len(V))
                if z==bad:
                    if not K0:continue
                    z^=sum(b<<j for j,b in enumerate(K0[0]))
                assert any(dot(z,repr_in(V,u))==b for u,b in C[i]);D[al]=z
            return D
        A,IA,_=memo[L[0]];B,IB,_=memo[R[0]];J=intersection(A,B,g)
        DA,DB=dp(L),dp(R);cols=A+B
        # Preserve real full local functional, not just an accepting bit.
        for al,x in DA.items():
            for be,y in DB.items():
                if any(dot(al,repr_in(IA,u))!=dot(be,repr_in(IB,u)) for u in J):continue
                rows=tuple(cols);rhs=[(x>>j)&1 for j in range(len(A))]+[(y>>j)&1 for j in range(len(B))]
                S0=sysval(rows,rhs,g);assert S0 is not None
                c=S0[0];z=sum(dot(c,u)<<j for j,u in enumerate(V))
                k=sum(dot(c,u)<<j for j,u in enumerate(I));D.setdefault(k,z)
        return D
    DD=[(t,memo[t[0]][0],memo[t[0]][1],dp(t)) for t in regions]
    R=basis(tuple(v for i in keep for v,b in C[i])+tuple(v for _,_,I,D in DD for v in I))
    assert len(Vall)-len(R)==sum(len(V)-len(I) for _,V,I,D in DD)
    S['discarded_rank_identity']+=1
    # Compile actual raw core: basis dual bits, genuine affine XOR gates,
    # original remaining literal constraints, each boundary profile table.
    n=len(R);C0=[];expr={};gates=[]
    def wire(u):
        nonlocal n
        mask=repr_in(R,u)
        if mask in expr:return expr[mask]
        js=[j for j in range(len(R)) if mask>>j&1]
        if not js:
            j=n;n+=1;C0.append(((j,0),));gates.append((j,()))
        else:
            j=js[0]
            for k in js[1:]:
                h=n;n+=1;C0.extend(cl((j,k,h),lambda x:sum(x)%2==0))
                gates.append((h,(j,k)));j=h
        expr[mask]=j;return j
    for i in keep:C0.append(tuple((wire(u),b) for u,b in C[i]))
    for t,V,I,D in DD:
        if len(D)==1<<len(I):
            S['transparent_regions']+=1;continue
        if not D:S['empty_profiles']+=1
        else:S['constrained_regions']+=1
        ids=tuple(wire(u) for u in I)
        for p in range(1<<len(I)):
            if p not in D:C0.append(tuple((v,1-((p>>j)&1)) for j,v in enumerate(ids)))
    C0.extend(((j,0),(j,1)) for j in range(len(R)))
    G=a.encode(tuple(C0));assert a.width(a.parse(G))==n
    def encode(c):
        w=[dot(c,u) for u in R]+[0]*(n-len(R))
        for j,vs0 in gates:w[j]=sum(w[v] for v in vs0)%2
        return a.mark(w)
    def project(W):
        assert a.verify(F,W)
        c,_=sysval([sum(v[j]<<i for i,v in enumerate(K)) for j in range(len(vs))],[W[v]^o[j] for j,v in enumerate(vs)],g)
        Z=encode(c);assert a.verify(G,Z);S['forward_lifts']+=1;return Z
    def lift(Z):
        assert a.verify(G,Z)
        r=sum(b<<j for j,b in enumerate(Z[:len(R)]))
        rows=list(R);rhs=[(r>>j)&1 for j in range(len(R))]
        for t,V,I,D in DD:
            # Check exact module overlap with current retained interface.
            assert all(u in tuple(R) or repr_in(R,u)>=0 for u in I)
            assert set(intersection(V,R,g))==set(I) or basis(intersection(V,R,g))==basis(I)
            alpha=sum(dot(r,repr_in(R,u))<<j for j,u in enumerate(I))
            z=D[alpha]
            rows.extend(V);rhs.extend((z>>j)&1 for j in range(len(V)))
        c=sysval(rows,rhs,g);assert c is not None;S['glue_checks']+=1;c=c[0]
        w=[0]*a.width(a.parse(F))
        for j,v in enumerate(vs):w[v]=o[j]^sum(((c>>i)&1)*K[i][j] for i in range(g))%2
        W=a.mark(w);assert a.verify(F,W);S['inverse_lifts']+=1;return W
    S['fixtures']+=1;S['old_raw_bits']+=len(F);S['new_raw_bits']+=len(G)
    S['eliminated_regions']+=len(DD);S['eliminated_clauses']+=len(rm);S['retained_rank']+=len(R);S['old_rank']+=len(Vall)
    S['boundary_entries']+=sum(len(D) for _,_,_,D in DD)
    return G,R,DD,project,lift,encode,g
def audit(F,cap,group=True):
    n=a.width(a.parse(F));N=normalize(F,cap,group)
    if N is None:
        assert not any(a.verify(F,a.mark(w)) for w in itertools.product((0,1),repeat=n));return
    G,R,DD,proj,lift,encode,g=N
    expected=set()
    for w in itertools.product((0,1),repeat=n):
        W=a.mark(w)
        if a.verify(F,W):S['old_words']+=1;expected.add(proj(W))
    got=set()
    for z in itertools.product((0,1),repeat=len(R)):
        c,_=sysval(R,z,g);Z=encode(c)
        if a.verify(G,Z):
            S['new_words']+=1;got.add(Z);assert a.verify(F,lift(Z))
    assert got==expected
for _ in range(95):
    n=rng.randrange(1,6);C=[]
    for j in range(rng.randrange(1,9)):
        vs=rng.sample(range(n),rng.randrange(1,min(n,4)+1));C.append(tuple((i,rng.randrange(2)) for i in vs))
    C.extend(((i,0),(i,1)) for i in range(n))
    audit(a.encode(tuple(C)),rng.randrange(3))
# Actual D1954-style padding: a star with many private groups, rank cuts <=1.
core=tuple(((i,1),(j,1)) for i,j in itertools.combinations(range(4),2))
F=a.encode(core);N=normalize(F,1)
for m in (4,8,16):
    G=a.encode(core+tuple(((4,1),)+tuple((5+3*i+j,1) for j in range(3)) for i in range(m)))
    M=normalize(G,1);assert M is not None
    # The disconnected star is a fully transparent removed region.
    assert M[0]==N[0];S['padding_invariant']+=1
    # genuine original positive core witness, original padding all ones.
    W=a.mark((1,)*(5+3*m));Z=M[3](W);assert a.verify(G,M[4](Z))
# Same gadget ATTACHED to core on x0, root split at the original boundary.
gadget=tuple(((0,1),)+tuple((4+3*i+j,1) for j in range(3)) for i in range(len(core)))
G=a.encode(core+gadget);M=normalize(G,1,False);N2=normalize(F,1,False)
assert M is not None
assert any(len(I)==1 and len(D)==2 for t,V,I,D in M[2]);S['attached_transparent']+=1
assert M[0]==N2[0] or len(M[1])<=len(N2[1])
W=a.mark((1,)*(4+3*len(core)));assert a.verify(G,M[4](M[3](W)))
print(S)
