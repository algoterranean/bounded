"""Actual lazy overflow refinement of overlapping local-hardness geometry.
All raw syntax pinned; fixture's private predicates are small toy circuits.
No precomputed potential catalogues are provided to the simulated teacher.
"""
from pathlib import Path
import importlib.util,sys,random,itertools,math
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1859);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
stats=dict(fixtures=0,rawbits=0,overflowbits=0,discoveries=0,solves=0,signs=0,lifts=0,prefixes=0,joinchecks=0,local_support_log_sum=0)
def msg(G,r):return len(G).to_bytes(8,'big')+bytes(G)+r
def sign(G):
    nonce=rng.randbytes(24);sig=sk.sign(msg(G,nonce));pk.verify(sig,msg(G,nonce));stats['signs']+=1
    return nonce,sig

def fixture(m,w):
    stride=2*w+1;blocks=[tuple(range(j*stride,(j+1)*stride)) for j in range(m)]
    scopes=[];priv=[];phis=[];nxt=m*stride
    for i in range(m):
        X=blocks[i];Y=blocks[(i+1)%m]
        scopes.append(X+Y);z0,z1,g=range(nxt,nxt+3);nxt+=3;priv.append((z0,z1,g))
        cs=[]
        # Local factor enforces equality on its first shared block and zero-u on second.
        # Each local boundary support has 2^(2w+2) rows; global projection has 4.
        for k in range(w):
            u,v=X[k],X[w+k]
            cs.extend([((u,0),(v,1)),((u,1),(v,0)),((Y[k],0),)])
            # second-half Y is genuinely unconstrained but explicitly present.
            cs.append(((Y[w+k],0),(Y[w+k],1)))
        for b,c in itertools.product((0,1),repeat=2):
            cs.append(((X[-1],1-b),(Y[-1],1-c),(z0,b^c)))
            cs.append(((z0,1-b),(z1,1-c),(g,b^c)))
        phis.append(tuple(cs))
    clauses=tuple(c for phi in phis for c in phi);F=a.encode(clauses)
    assert a.parse(F)==clauses;stats['rawbits']+=len(F)
    stats['local_support_log_sum']+=m*(2*w+2)
    def witness(mode):
        word=[0]*nxt
        for j,b in enumerate(mode):word[blocks[j][-1]]=b
        for i,(z0,z1,g) in enumerate(priv):
            word[z0]=mode[i]^mode[(i+1)%m]
            word[z1]=rng.randrange(2);word[g]=word[z0]^word[z1]
        W=a.mark(word);assert a.verify(F,W);return W
    def overflow(i,D):
        extra=tuple(tuple((v,1-b) for v,b in zip(scopes[i],row)) for row in sorted(D[i]))
        return a.encode(clauses+extra)
    def restrict(i,row):
        b=dict(zip(scopes[i],row));imap={x:j for j,x in enumerate(priv[i])}
        out=[]
        for c in phis[i]:
            if any(v in b and b[v]==s for v,s in c):continue
            out.append(tuple((imap[v],s) for v,s in c if v not in b))
        G=a.encode(tuple(out));assert a.width(a.parse(G))==3;return G
    # Verified tree layout: triangle bag with half weights, otherwise same cycle bags
    # as Z1851 (cover factors 0 and i), but no boundary row catalogues given.
    bags=[sorted(set(blocks[0]+blocks[i]+blocks[i+1])) for i in range(1,m-1)]
    assigned=[[] for _ in bags];assigned[0].append(0);assigned[-1].append(m-1)
    for i in range(1,m-1):assigned[i-1].append(i)
    def join(D,P):
        stats['joinchecks']+=1
        if any(not rows for rows in D):return None
        cat=[[dict(zip(scopes[i],row)) for row in sorted(D[i])] for i in range(m)]
        b_rows=[];b_labels=[]
        for j,B in enumerate(bags):
            cover=list(range(3)) if m==3 else [0,j+1]
            assert all(sum(int(x in scopes[i]) for i in cover)>=(2 if m==3 else 1) for x in B)
            bound=math.prod(len(cat[i]) for i in cover);prefixes=[{}]
            for x in B:
                new=[]
                for old in prefixes:
                    for bit in (0,1):
                        pre={**old,x:bit}
                        if all(any(all(pre[z]==b for z,b in row.items() if z in pre) for row in cat[i]) for i in cover):
                            new.append(pre)
                prefixes=new;stats['prefixes']+=len(prefixes)
                assert len(prefixes)**(2 if m==3 else 1)<=bound
            good=[];labs=[]
            for row in prefixes:
                ll=[(i,tuple(row[x] for x in scopes[i])) for i in assigned[j]]
                if all(tag in P for tag in ll):good.append(row);labs.append(ll)
            b_rows.append(good);b_labels.append(labs)
        # Actual bottom-up mask evaluation with shared row indexes and backtrack pointers.
        live=[[] for _ in bags];link={}
        for j in reversed(range(len(bags))):
            for r,v in enumerate(b_rows[j]):
                if j==len(bags)-1:live[j].append(r);continue
                u=next((k for k in live[j+1] if all(v[x]==b for x,b in b_rows[j+1][k].items() if x in v)),None)
                if u is not None:live[j].append(r);link[j,r]=u
        if not live[0]:return None
        r=live[0][0];boundary={};sel={}
        for j in range(len(bags)):
            for x,b in b_rows[j][r].items():
                assert x not in boundary or boundary[x]==b;boundary[x]=b
            for i,row in b_labels[j][r]:assert i not in sel;sel[i]=row
            if j+1<len(bags):r=link[j,r]
        return boundary,sel
    def lift(sol,P,G):
        B,S=sol;W=[0]*nxt
        for x,b in B.items():W[x]=b
        for i,row in S.items():
            assert (i,row) in P and a.verify(G[i,row],P[i,row])
            for x,b in zip(priv[i],a.unmark(P[i,row])):W[x]=b
        W=a.mark(W);assert a.verify(F,W)
    # Check exact global projections by enumerating only mode controls; equality and zero
    # constraints independently force all other boundary bits to 0.
    # This test oracle is explicitly NOT retained as teacher catalogue or read during refinement.
    support=[set() for _ in range(m)]
    for mode in itertools.product((0,1),repeat=m):
        W=witness(mode)
        for i in range(m):support[i].add(tuple(W[x] for x in scopes[i]))
    assert all(len(s)==4 for s in support)
    sign(F);initial=witness([0]*m);del initial
    D=[set() for _ in range(m)];P={};G={};fuel=8*m
    while True:
        sol=join(D,P)
        if sol is not None:
            lift(sol,P,G);stats['lifts']+=1;break
        E=[overflow(i,D) for i in range(m)]
        stats['overflowbits']+=sum(len(e) for e in E)
        active=[(('overflow',i),sign(e)) for i,e in enumerate(E)]
        active.extend(((('local',i,row),sign(g)) for (i,row),g in G.items() if (i,row) not in P))
        W=witness([rng.randrange(2) for _ in range(m)])
        rows=[tuple(W[x] for x in sc) for sc in scopes]
        missing=[i for i,row in enumerate(rows) if row not in D[i]]
        unresolved=[(i,row) for i,row in enumerate(rows) if row in D[i] and (i,row) not in P]
        # Exposed raw witness must hit an active signed overflow or known-row cut.
        assert missing or unresolved
        # Alternate overflow/local choices whenever both genuinely possible.
        if missing and (not unresolved or rng.randrange(2)==0):
            i=rng.choice(missing);row=rows[i]
            assert a.verify(E[i],W)
            # Old-state root + retained row only reconstruct new local atom and overflow.
            D[i].add(row);G[i,row]=restrict(i,row)
            assert not a.verify(overflow(i,D),W)
            stats['discoveries']+=1
        else:
            i,row=rng.choice(unresolved);p=a.mark(tuple(W[x] for x in priv[i]))
            assert a.verify(G[i,row],p)
            z0,z1=p[:2];canonical=a.mark((z0,z1,z0^z1));assert a.verify(G[i,row],canonical)
            P[i,row]=canonical;stats['solves']+=1
        del W,E,active,rows
        fuel-=1;assert fuel==8*m-sum(map(len,D))-len(P) and fuel>=0
        assert all(d<=s for d,s in zip(D,support)) # auditor only
    stats['fixtures']+=1
for _ in range(14):fixture(rng.randrange(3,6),rng.randrange(4,13))
print(stats)
