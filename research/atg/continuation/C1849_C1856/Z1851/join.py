"""Exact pinned raw cyclic sparse-support join fixture; not arbitrary-source coverage."""
from pathlib import Path
import importlib.util,sys,random,itertools,math
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1851);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
counts=dict(fixtures=0,negative=0,prefixes=0,bags=0,rows=0,compat=0,rawbits=0,signs=0,promos=0,lifts=0,brute=0)
def msg(G,R):return len(G).to_bytes(8,'big')+bytes(G)+R
def onehot(w,j):return tuple(int(i==j) for i in range(w))
def local(n):
    s=[rng.randrange(2) for _ in range(n)]
    # genuine XOR extension gate and selected output, plus random satisfied clauses
    g=s[0]^s[1];cs=[]
    for x,y in itertools.product(range(2),repeat=2):
        cs.append(((0,1-x),(1,1-y),(n,x^y)))
    cs.append(((n,g),))
    for _ in range(3):
        idx=rng.sample(range(n),min(3,n))
        vals=[rng.randrange(2) for _ in idx];vals[0]=s[idx[0]]
        cs.append(tuple(zip(idx,vals)))
    G=a.encode(tuple(cs));word=a.mark(s+[g]);assert a.verify(G,word)
    return G,word
def fixture(m,w,n,negative=False):
    blocks=[tuple(range(j*w,(j+1)*w)) for j in range(m)]
    guarantee=[rng.randrange(w) for _ in range(m)]
    scopes=[];pairs=[];catalogues=[];atoms=[];secrets={};Fclauses=[]
    for i in range(m):
        j=(i+1)%m;scopes.append(blocks[i]+blocks[j])
        if negative: ps={(0,1),(1,0)}
        else:
            ps={(guarantee[i],guarantee[j])}
            ps.update((rng.randrange(w),rng.randrange(w)) for _ in range(rng.randrange(4,11)))
        ps=sorted(ps);pairs.append(ps)
        catalogue=[dict(zip(scopes[-1],onehot(w,x)+onehot(w,y))) for x,y in ps]
        catalogues.append(catalogue);rowatoms=[]
        for r in range(len(ps)):
            G,s=local(n);rowatoms.append(G);secrets[i,r]=s
        atoms.append(rowatoms)
    # Actual raw compiler, private word per factor, selector guards row value and local predicate.
    nxt=m*w;ts=[];xs=[]
    for i in range(m):
        rown=len(pairs[i]);t=list(range(nxt,nxt+rown));nxt+=rown;ts.append(t)
        x=list(range(nxt,nxt+n+1));nxt+=n+1;xs.append(x)
        Fclauses.append(tuple((q,1) for q in t))
        for q,r in itertools.combinations(t,2):Fclauses.append(((q,0),(r,0)))
        for r,sel in enumerate(t):
            Fclauses.extend(((sel,0),(b,v)) for b,v in catalogues[i][r].items())
            Fclauses.extend(((sel,0),)+tuple((x[v],b) for v,b in c) for c in a.parse(atoms[i][r]))
    F=a.encode(tuple(Fclauses));assert a.parse(F)==tuple(Fclauses)
    counts['rawbits']+=len(F)+sum(len(G) for ar in atoms for G in ar)
    # Bag chain (B0,Bi,Bi+1), assigned factor scopes occur once.
    bags=[sorted(set(blocks[0]+blocks[i]+blocks[i+1])) for i in range(1,m-1)]
    assigned=[[] for b in bags];assigned[0].append(0);assigned[-1].append(m-1)
    for i in range(1,m-1):assigned[i-1].append(i)
    b_rows=[];b_labels=[]
    for j,B in enumerate(bags):
        cover=list(range(3)) if m==3 else [0,j+1]
        # Fractional half-weight triangle; otherwise two integral cover factors.
        assert all(sum(int(x in scopes[i]) for i in cover)>=(2 if m==3 else 1) for x in B)
        bound=math.prod(len(catalogues[i]) for i in cover)
        prefixes=[{}]
        for x in B:
            nxtrows=[]
            for old in prefixes:
                for bit in (0,1):
                    prefix={**old,x:bit}
                    if all(any(all(v==prefix[z] for z,v in r.items() if z in prefix)
                               for r in catalogues[i]) for i in cover):
                        nxtrows.append(prefix)
            prefixes=nxtrows;counts['prefixes']+=len(prefixes)
            assert len(prefixes)**(2 if m==3 else 1)<=bound
        good=[];labs=[]
        for row in prefixes:
            ll=[]
            for i in assigned[j]:
                r=next((r for r,v in enumerate(catalogues[i]) if all(row[z]==b for z,b in v.items())),None)
                if r is None:break
                ll.append((i,r))
            else:good.append(row);labs.append(tuple(ll))
        b_rows.append(good);b_labels.append(labs)
        counts['bags']+=1;counts['rows']+=len(good)
    # Actual monotone receipt DAG evaluating child row compatibility.
    compat=[]
    for j in range(len(bags)-1):
        edges=[]
        for v in b_rows[j]:
            choices=[r for r,u in enumerate(b_rows[j+1]) if all(u[x]==b for x,b in v.items() if x in u)]
            edges.append(choices);counts['compat']+=len(choices)
        compat.append(edges)
    def solve(P):
        live=[[] for _ in bags];choice={}
        for j in reversed(range(len(bags))):
            for r,lab in enumerate(b_labels[j]):
                if not all(key in P for key in lab):continue
                if j==len(bags)-1:live[j].append(r)
                else:
                    child=next((h for h in compat[j][r] if h in live[j+1]),None)
                    if child is not None:live[j].append(r);choice[j,r]=child
        if not live[0]:return None
        r=live[0][0];selection={};boundary={}
        for j in range(len(bags)):
            for x,b in b_rows[j][r].items():
                assert x not in boundary or boundary[x]==b
                boundary[x]=b
            for i,u in b_labels[j][r]:assert i not in selection;selection[i]=u
            if j+1<len(bags):r=choice[j,r]
        return selection,boundary
    def actual_lift(selection,boundary,P):
        word=[0]*nxt
        for x,b in boundary.items():word[x]=b
        for i,r in selection.items():
            assert (i,r) in P and a.verify(atoms[i][r],P[i,r])
            word[ts[i][r]]=1
            for x,b in zip(xs[i],a.unmark(P[i,r])):word[x]=b
        W=a.mark(word);assert a.verify(F,W);return W
    allkeys=set(secrets)
    possible=[]
    for vals in itertools.product(range(w),repeat=m):
        selection={i:pairs[i].index((vals[i],vals[(i+1)%m])) for i in range(m) if (vals[i],vals[(i+1)%m]) in pairs[i]}
        if len(selection)==m:possible.append((selection,{x:b for i,bl in enumerate(blocks) for x,b in zip(bl,onehot(w,vals[i]))}))
        counts['brute']+=1
    assert bool(possible)==(solve(allkeys) is not None)
    if negative:
        assert not possible;counts['negative']+=1;return
    assert possible
    nonce=rng.randbytes(24);s=sk.sign(msg(F,nonce));pk.verify(s,msg(F,nonce));counts['signs']+=1
    W=actual_lift(*possible[0],secrets);del W
    # root exposure triggers deterministic receipt, no retained witness
    P={};fuel=len(allkeys)
    while solve(set(P)) is None:
        D=allkeys-set(P);assert solve(allkeys-D) is None
        signed=[]
        for i,r in sorted(D):
            G=atoms[i][r];nonce=rng.randbytes(24);sigma=sk.sign(msg(G,nonce));pk.verify(sigma,msg(G,nonce));signed.append(((i,r),nonce,sigma))
        counts['signs']+=len(signed)
        sel,bound=rng.choice(possible);W=actual_lift(sel,bound,secrets)
        # arbitrary genuine selected row hits the signed cut
        key=next((i,r) for i,r in sel.items() if (i,r) in D);i,r=key
        assert W[ts[i][r]]==1 and all(W[x]==b for x,b in catalogues[i][r].items())
        localword=a.mark(tuple(W[x] for x in xs[i]));assert a.verify(atoms[i][r],localword)
        inputs=tuple(localword[:n]);canonical=a.mark(inputs+(inputs[0]^inputs[1],));assert a.verify(atoms[i][r],canonical)
        P[key]=canonical;del W,localword,signed
        fuel-=1;counts['promos']+=1;assert fuel==len(allkeys)-len(P)
    actual_lift(*solve(set(P)),P);counts['lifts']+=1;counts['fixtures']+=1
for _ in range(22):fixture(rng.randrange(3,6),rng.randrange(3,6),rng.randrange(3,6))
for _ in range(6):fixture(3,rng.randrange(3,6),3,negative=True)
print(counts)
