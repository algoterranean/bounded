from pathlib import Path
import importlib.util,sys,itertools,random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('raw1894',p);a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1894);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
S=dict(grids=0,cells=0,prefix_signatures=0,suffix_witnesses=0,packed_lookups=0,source_dags=0,raw_assignments=0,pin_tests=0,greedy_steps=0,minima=0,negative_sources=0,comparator_lifts=0)
def bits(x,w):return tuple((x>>j)&1 for j in range(w-1,-1,-1))
def pack(xs):
    return len(xs).to_bytes(4,'big')+b''.join(len(x).to_bytes(4,'big')+x for x in xs)
def unpack(w):
    n=int.from_bytes(w[:4],'big');off=4;out=[]
    for _ in range(n):
        z=int.from_bytes(w[off:off+4],'big');off+=4;out.append(w[off:off+z]);off+=z
    assert off==len(w);return out
def message(G):return len(G).to_bytes(8,'big')+bytes(G)
def grid(n,k,w):
    perm=list(range(1<<w));rng.shuffle(perm);C={};X={};Sig={}
    for r in range(n):
        cut=k+r%(k+1);assert k<=cut<=2*k<n
        for t in range(n):
            x=rng.randrange(1<<w);y=perm[x];X[r,t]=bits(x,w)
            C[r,t]=a.encode(tuple(tuple((j,1-b) for j,b in enumerate(bits(z,w))) for z in range(1<<w) if perm[z]!=y))
            if t<cut:Sig[r,t]=sk.sign(message(C[r,t]));S['prefix_signatures']+=1
            else:S['suffix_witnesses']+=1
    # Frame both complete grid packs in row-major per-cut positions; compare to
    # separate independently computed coordinate lookup and verify exact raw record.
    P=pack([Sig[r,t] for r,t in sorted(Sig)]);T=pack([bytes(X[r,t]) for r,t in sorted(X) if (r,t) not in Sig])
    pp=unpack(P);tt=unpack(T);known={};ip=it=0
    for r,t in sorted(C):
        if t<k+r%(k+1):pk.verify(pp[ip],message(C[r,t]));assert pp[ip]==Sig[r,t];ip+=1;known[r,t]=None
        else:
            z=tuple(tt[it]);it+=1;assert z==X[r,t] and a.verify(C[r,t],a.mark(z));known[r,t]=z
        S['packed_lookups']+=1
    assert ip==len(pp) and it==len(tt)
    S['grids']+=1;S['cells']+=n*n
    return C,known,X

def activation(C,known,X,w):
    # Three leaf copies, shared sub-DAG and mandatory root, arbitrary raw bit order.
    keys=[rng.choice(list(C)) for _ in range(3)];N=6;child={3:tuple(rng.sample(range(3),2)),4:tuple(rng.sample(range(4),2)),5:(3,4)}
    op={v:rng.choice(('AND','OR')) for v in child}
    total=N+3*w;perm=list(range(total));rng.shuffle(perm);A=perm[:N];B=[perm[N+i*w:N+(i+1)*w] for i in range(3)]
    cs=[((A[5],1),)]+[((q,0),(q,1)) for q in A]
    for v,key in enumerate(keys):
        cs.extend(((A[v],0),)+tuple((B[v][j],s) for j,s in c) for c in a.parse(C[key]))
        cs.extend(((A[v],1),(j,0)) for j in B[v])
    for v,ch in child.items():
        if op[v]=='AND':cs.extend(((A[v],0),(A[u],1)) for u in ch)
        else:cs.append(((A[v],0),)+tuple((A[u],1) for u in ch))
    F=a.encode(tuple(cs));assert a.width(a.parse(F))==total
    def witness(act,records):
        out=[0]*total
        for v,b in enumerate(act):out[A[v]]=b
        for v,key in enumerate(keys):
            if act[v]:
                for j,b in zip(B[v],records[key]):out[j]=b
        return tuple(out)
    def feasible(pins):
        poss=[];mandatory=[]
        def ok(j,b):return j not in pins or pins[j]==b
        for v in range(N):
            off=ok(A[v],0);on=ok(A[v],1)
            if v<3:
                off=off and all(ok(j,0) for j in B[v]);z=known[keys[v]]
                on=on and z is not None and all(ok(j,b) for j,b in zip(B[v],z))
            else:
                on=on and (all(poss[u] for u in child[v]) if op[v]=='AND' else any(poss[u] for u in child[v]))
            poss.append(on);mandatory.append(not off or v==5)
        if any(m and not b for m,b in zip(mandatory,poss)):return None
        z=witness(poss,known);assert a.verify(F,a.mark(z)) and all(z[j]==b for j,b in pins.items());return z
    actual=[];ambient=[]
    for act in itertools.product((0,1),repeat=N):
        z=witness(act,X)
        if not a.verify(F,a.mark(z)):continue
        ambient.append(z)
        if all(not act[v] or known[keys[v]] is not None for v in range(3)):actual.append(z)
    S['raw_assignments']+=len(ambient);S['source_dags']+=1
    for _ in range(20):
        pins={j:rng.randrange(2) for j in rng.sample(range(total),rng.randrange(0,total+1))}
        expected=[z for z in actual if all(z[j]==b for j,b in pins.items())]
        got=feasible(pins);assert (got is not None)==bool(expected)
        if got is not None:assert got in expected
        S['pin_tests']+=1
    if not actual:assert feasible({}) is None;S['negative_sources']+=1;return
    pins={}
    for j in range(total):
        pins[j]=0
        if feasible(pins) is None:pins[j]=1
        assert feasible(pins) is not None;S['greedy_steps']+=1
    z=tuple(pins[j] for j in range(total));assert z==min(actual);S['minima']+=1
    # Exact comparator's rejected prefix branch for any ambient smaller witness
    # must activate an omitted signed leaf, hence no internally valid smaller one.
    # Encode the exact R1873 comparison with actual marked first-difference selectors.
    sels=tuple(range(total,2*total));lc=list(a.parse(F));lc.append(tuple((s,1) for s in sels))
    for i,v in enumerate(sels):
        if not z[i]:lc.append(((v,0),));continue
        lc.append(((v,0),(i,0)));lc.extend(((v,0),(q,z[q])) for q in range(i))
    Less=a.encode(tuple(lc));assert a.width(a.parse(Less))==2*total
    for u in ambient:
        if u>=z:continue
        j=next(i for i in range(total) if z[i]!=u[i]);assert z[j]==1 and u[j]==0
        ext=u+tuple(int(q==j) for q in range(total));assert a.verify(Less,a.mark(ext))
        pin={i:z[i] for i in range(j)};pin[j]=0;assert feasible(pin) is None
        assert any(u[A[v]] and known[keys[v]] is None for v in range(3));S['comparator_lifts']+=1
for _ in range(8):
    k=rng.randrange(1,3);n=2*k+1;w=2;C,K,X=grid(n,k,w)
    for _ in range(6):activation(C,K,X,w)
print(S)
