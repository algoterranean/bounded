"""Actual bidirectional proof-DAG leaf quotient, direct-sum prime moments."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C2009_C2016/Z2011/check.py'
ns={'__file__':str(p),'__name__':'z2011_support'}
exec(p.read_text().rsplit('for _ in range(90):',1)[0],ns)
a=ns['a'];Ring=ns['Ring'];primes=ns['primes'];count_words=ns['count_words'];recover=ns['recover'];rng=random.Random(2019)
q=here.parents[1]/'C1977_C1984/A1981/check.py'
nd={'__file__':str(q),'__name__':'a1981_support'}
exec(q.read_text().split('fixtures=prooflines=pairs=reject=projection=ordinary=core=0')[0],nd)
dp=nd['dp'];verify_dp=nd['verify']
S=dict(graph_nodes=0,edges=0,dp_lines=0,paths=0,canonical_leaves=0,
       leaf_duplicate=0,forward=0,reverse=0,quotient_words=0,coefficients=0,
       direct_contractions=0,prime_recover=0,local_recover=0,
       hidden_private=0,forward_only_obstruction=0,forged_shell=0)
def tidy(C):
    out=[]
    for cl in C:
        t=tuple(sorted(set(cl)))
        if any((v,b^1) in t for v,b in t) or t in out:continue
        out.append(t)
    return tuple(out)
def union(leaves):
    # exact literal deduplication, stable first occurrence.
    uniq=list(dict.fromkeys(leaves));L=len(uniq);offset=[];m=L
    C=[tuple((i,1) for i in range(L))]
    C.extend(((i,0),(j,0)) for i,j in itertools.combinations(range(L),2))
    for j,F in enumerate(uniq):
        n=a.width(a.parse(F));offset.append(m)
        C.extend(((j,0),)+tuple((m+v,b) for v,b in cl) for cl in a.parse(F))
        C.extend(((j,1),(m+v,0)) for v in range(n));m+=n
    G=a.encode(tidy(C));assert a.width(a.parse(G))==m
    return G,uniq,offset,m
def encode_union(info,j,w):
    G,L,O,m=info;assert a.verify(L[j],w)
    x=[0]*m;x[j]=1;n=a.width(a.parse(L[j]))
    x[O[j]:O[j]+n]=w[:n];z=a.mark(x);assert a.verify(G,z);return z
def decode_union(info,z):
    G,L,O,m=info;assert a.verify(G,z)
    js=[j for j in range(len(L)) if z[j]];assert len(js)==1;j=js[0]
    n=a.width(a.parse(L[j]));w=a.mark(z[O[j]:O[j]+n]);assert a.verify(L[j],w)
    assert z==encode_union(info,j,w)
    return j,w
def shell(base,tag,extra):
    m=a.width(a.parse(base));C=[];order=[];n=m
    for cl in a.parse(base):
        C.extend((tuple(cl)+((n,0),),tuple(cl)+((n,1),)));order.append(n);n+=1
    # Actual nonlinear/private choice is guarded by base bit x0.
    # Each private field equals x0 xor tag, with exact local clauses.
    forced=[]
    for i in range(extra):
        C.extend((((0,0),(n,1^tag)),((0,1),(n,tag))))
        forced.append(n);order.append(n);n+=1
    F=a.encode(tuple(C));assert a.width(a.parse(F))==n
    # Actual A1981 ordinary resolution provenance of forward projection.
    cur,log,w,pairs=dp(F,order,max(len(c) for c in a.parse(base)))
    assert verify_dp(F,log)[0] and set(cur)==set(map(frozenset,a.parse(base)))
    S['dp_lines']+=len(log)
    return F,m,forced,tag,order,base
def section(desc,z,fill=0):
    F,m,forced,tag,order,base=desc;assert a.verify(base,z)
    x=list(z[:m])+[fill]*(a.width(a.parse(F))-m)
    for j in forced:x[j]=x[0]^tag
    w=a.mark(x);assert a.verify(F,w);S['reverse']+=1;return w
def project(desc,w):
    F,m,forced,tag,order,base=desc;assert a.verify(F,w)
    z=a.mark(w[:m]);assert a.verify(base,z);S['forward']+=1;return z
def tensor_leaf(F,R,off):
    C=a.parse(F);m=a.width(C);fac=[]
    for cl in C:
        ids=tuple(sorted({v for v,b in cl}));T={}
        for z in range(1<<len(ids)):
            T[z]=R.one if any((z>>ids.index(v)&1)==b for v,b in cl) else R.zero
        fac.append((ids,T))
    for j in range(m):fac.append(((j,),{0:R.weight(off+j,0),1:R.weight(off+j,1)}))
    def merge(A,B):
        x,T=A;y,U=B;V=tuple(sorted(set(x)|set(y)));W={}
        for z in range(1<<len(V)):
            i=sum((z>>V.index(v)&1)<<j for j,v in enumerate(x))
            k=sum((z>>V.index(v)&1)<<j for j,v in enumerate(y))
            W[z]=R.mul(T[i],U[k])
        S['direct_contractions']+=1
        return V,W
    for v in range(m):
        hit=[f for f in fac if v in f[0]];fac=[f for f in fac if v not in f[0]]
        term=hit[0]
        for f in hit[1:]:term=merge(term,f)
        ids,T=term;J=tuple(u for u in ids if u!=v);U={z:R.zero for z in range(1<<len(J))}
        for z,t in T.items():
            q=sum((z>>ids.index(u)&1)<<j for j,u in enumerate(J));U[q]=R.add(U[q],t)
        fac.append((J,U))
    result=R.one
    for ids,T in fac:assert not ids;result=R.mul(result,T[0])
    return result
def direct_moments(info,p):
    G,L,O,m=info;R=Ring(p,m);t=R.zero
    for j,F in enumerate(L):
        t=R.add(t,R.mul(R.weight(j,1),tensor_leaf(F,R,O[j])))
    return t
def witness_int(w,m):return sum(w[j]<<j for j in range(m))
def recover_union(info,cap):
    G,L,O,m=info
    for p in primes(m*(cap-1)+1):
        T=direct_moments(info,p)
        for r in range(p):
            if T[0]>>r&1:
                z=a.mark(tuple((T[j+1]>>r)&1 for j in range(m)))
                if a.verify(G,z):S['prime_recover']+=1;return z
    return None
def leaf_target(target):
    # Actual 3-bit triangular permutation, deterministic 2 XOR gate fields.
    C=[((0,target&1),)]
    for j in (1,2):
        v=3+j-1
        for x in itertools.product((0,1),repeat=3):
            if x[2]!=x[0]^x[1]:C.append(tuple((u,1-b) for u,b in zip((j-1,j,v),x)))
        C.append(((v,target>>j&1),))
    return a.encode(tuple(C))
for levels in (3,6,10):
    A=leaf_target(1);B=leaf_target(6);C=a.encode((((0,0),),((0,1),)))
    # Four terminal node ids, just three distinct real keys.
    L=[A,B,A,C];info=union(L);base,uniq,O,m=info
    assert len(uniq)==3
    S['canonical_leaves']+=len(uniq);S['leaf_duplicate']+=len(L)-len(uniq)
    expected=[]
    for j,F in enumerate(uniq):
        for x in count_words(F):expected.append(encode_union(info,j,a.mark(tuple((x>>v)&1 for v in range(a.width(a.parse(F)))))))
    assert len(expected)==2
    S['quotient_words']+=len(expected)
    for p in (2,3,5,7):
        T=direct_moments(info,p)
        for r in range(p):
            ws=[w for w in expected if witness_int(w,m)%p==r]
            assert T[0]>>r&1==len(ws)%2
            for j in range(m):assert T[j+1]>>r&1==sum(w[j] for w in ws)%2
            S['coefficients']+=m+1
    z=recover_union(info,2);assert z is not None
    # Shared proof DAG: two actual different private-shell keys per layer.
    # Bottom edges to all four leaf ids, higher edges to both prior shells.
    nodes=[];edges=[]
    for F in L:nodes.append(('leaf',F,None));edges.append([])
    for l in range(levels):
        for b in (0,1):
            d=shell(base,b,l+1);nodes.append(('shell',d[0],d))
            edges.append(list(range(4)) if l==0 else [4+2*(l-1),5+2*(l-1)])
    root=len(nodes)-1
    pc=[1]*4
    for i in range(4,len(nodes)):pc.append(sum(pc[j] for j in edges[i]))
    S['paths']+=pc[root];S['graph_nodes']+=len(nodes);S['edges']+=sum(map(len,edges))
    # Dedupe exact terminal keys; choose one actual path to each key by
    # dynamic reachability, not path enumeration.
    paths={i:{nodes[i][1]:(i,)} for i in range(4)}
    for i in range(4,len(nodes)):
        paths[i]={}
        for j in edges[i]:
            assert j<i
            for F,P in paths[j].items():paths[i].setdefault(F,(i,)+P)
    assert set(paths[root])==set(uniq)
    def down(i,j,w):
        assert j in edges[i];d=nodes[i][2];z=project(d,w)
        if nodes[j][0]=='shell':return section(nodes[j][2],z)
        k,u=decode_union(info,z)
        return u if uniq[k]==nodes[j][1] else None
    def up(i,j,w):
        assert j in edges[i]
        if nodes[j][0]=='shell':z=project(nodes[j][2],w)
        else:z=encode_union(info,uniq.index(nodes[j][1]),w)
        return section(nodes[i][2],z)
    # Genuine arbitrary old private bit completions; actual path descent.
    for v in expected:
        w=section(nodes[root][2],v,fill=1)
        assert any(w[k]!=section(nodes[root][2],v,fill=0)[k] for k in nodes[root][2][4] if k not in nodes[root][2][2])
        S['hidden_private']+=1
        i=root
        while nodes[i][0]=='shell':
            for j in edges[i]:
                u=down(i,j,w)
                if u is not None:
                    assert a.verify(nodes[j][1],u);i,w=j,u;break
            else:raise AssertionError('actual cover lost')
        assert a.verify(nodes[i][1],w)
    j,w=decode_union(info,z);P=paths[root][uniq[j]]
    for i,k in reversed(tuple(zip(P,P[1:]))):w=up(i,k,w)
    assert a.verify(nodes[root][1],w)
    # Separate local retrieval: only one true leaf contraction is needed,
    # even if all other leaves are ignored/unknown. Fixed representative path.
    F=uniq[1];w=recover(F,1);assert w is not None
    P=paths[root][F]
    for i,k in reversed(tuple(zip(P,P[1:]))):w=up(i,k,w)
    assert a.verify(nodes[root][1],w);S['local_recover']+=1
    # A forged shell with a missing guard fails actual syntactic DP core equality.
    d=nodes[root][2];bad=a.encode(tuple(a.parse(d[0])[1:]))
    cur,log,w,pairs=dp(bad,d[4],max(len(c) for c in a.parse(base)))
    assert verify_dp(bad,log)[0] and set(cur)!=set(map(frozenset,a.parse(base)))
    S['forged_shell']+=1
# Genuine forward-only relative proof can project an arbitrary contradictory
# original H AND x0 to the unique true root x0=1; no reverse section exists.
root=a.encode((((0,1),),));F=a.encode((((0,1),),((1,0),),((1,1),)))
assert len(count_words(root))==1 and not count_words(F)
S['forward_only_obstruction']+=1
print(S)
