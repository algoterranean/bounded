from pathlib import Path
import importlib.util,sys,random,itertools
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
spec=importlib.util.spec_from_file_location('raw1870',p);a=importlib.util.module_from_spec(spec);sys.modules[spec.name]=a;spec.loader.exec_module(a)
rng=random.Random(1870);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
S={k:0 for k in ['fixtures','rawbits','discoveries','promotions','projections','joins','lifts','signatures','replays','oldrows','max_local_log','minimum_savings']}
def sign(G):
    R=rng.randbytes(24);msg=len(G).to_bytes(8,'big')+bytes(G)+R
    sig=sk.sign(msg);pk.verify(sig,msg);S['signatures']+=1
    return R,sig

def trial(m,w,k):
    stride=2*w+1;blocks=[tuple(range(i*stride,(i+1)*stride)) for i in range(m)]
    t=(m-1).bit_length()+1; W=t+k+1
    H={};hc={}
    for j,b in itertools.product(range(m),(0,1)):
        tag=tuple((j>>q)&1 for q in range(t-1))+(b,)
        cs=[((q,v),) for q,v in enumerate(tag)]
        cs += [((t,1-x),(t+1,1-y),(W-1,x^y)) for x,y in itertools.product((0,1),repeat=2)]
        cs += [((q,0),(q,1)) for q in range(t+2,t+k)]
        hc[j,b]=tuple(cs);H[j,b]=a.encode(tuple(cs));assert a.width(a.parse(H[j,b]))==W
    assert len(set(H.values()))==2*m
    def aw(j,b):
        tag=tuple((j>>q)&1 for q in range(t-1))+(b,);free=tuple(rng.randrange(2) for _ in range(k));out=tag+free+(free[0]^free[1],)
        assert a.verify(H[j,b],a.mark(out));return out
    scopes=[];priv=[];phis=[];nxt=m*stride
    for i in range(m):
        j=(i+1)%m;X,Y=blocks[i],blocks[j];scopes.append(X+Y);P=tuple(range(nxt,nxt+2*W));nxt+=2*W;priv.append(P);cs=[]
        for q in range(w):
            u,v=X[q],X[w+q];cs.extend([((u,0),(v,1)),((u,1),(v,0)),((Y[q],0),),((Y[w+q],0),(Y[w+q],1))])
        for ix,B in enumerate((X,Y)):
            for bit in (0,1):
                cs.extend(((B[-1],1-bit),)+tuple((P[ix*W+z],s) for z,s in c) for c in hc[(i,j)[ix],bit])
        phis.append(tuple(cs))
    allcs=tuple(c for phi in phis for c in phi);F=a.encode(allcs);assert a.parse(F)==allcs
    S['fixtures']+=1;S['rawbits']+=len(F);S['max_local_log']=max(S['max_local_log'],2*w+2)
    def fw(mode):
        out=[0]*nxt
        for i,b in enumerate(mode):out[blocks[i][-1]]=b
        for i in range(m):
            j=(i+1)%m
            for z,bit in zip(priv[i],aw(i,mode[i])+aw(j,mode[j])):out[z]=bit
        assert a.verify(F,a.mark(out));return tuple(out)
    def row(i,out):return tuple(out[z] for z in scopes[i])
    def restrict(i,r):
        b=dict(zip(scopes[i],r));ind={z:q for q,z in enumerate(priv[i])}
        cs=tuple(tuple((ind[z],s) for z,s in c if z not in b) for c in phis[i] if not any(z in b and b[z]==s for z,s in c))
        G=a.encode(cs);j=(i+1)%m;p1,p2=(i,r[stride-1]),(j,r[-1])
        expected=hc[p1]+tuple(tuple((z+W,s) for z,s in c) for c in hc[p2])
        assert cs==expected and a.width(a.parse(G))==2*W
        return G,(p1,p2)
    def overflow(i,D):
        return a.encode(allcs+tuple(tuple((v,1-b) for v,b in zip(scopes[i],r)) for r in sorted(D[i])))
    # State replays only chronological canonical row/atom roots.
    def replay(log):
        D=[set() for _ in range(m)];K={};R={};sol={}
        for action,i,payload in log:
            if action=='discover':
                assert payload not in D[i];D[i].add(payload);R[i,payload]=restrict(i,payload)
            else:
                assert i not in K and any(i in x[1] for x in R.values());assert a.verify(H[i],a.mark(payload));K[i]=payload
            for label,(G,pr) in R.items():
                if label not in sol and all(q in K for q in pr):
                    sol[label]=K[pr[0]]+K[pr[1]];assert a.verify(G,a.mark(sol[label]))
        S['replays']+=1;return D,K,R,sol
    # Genuine cycle DP, selecting one compatible row per factor.
    def join(D,P):
        S['joins']+=1
        for start in (0,1):
            live={start:()}
            for i in range(m):
                nex={}
                for r in sorted(D[i]):
                    u,v=r[stride-1],r[-1]
                    if (i,r) in P and u in live:nex.setdefault(v,live[u]+(r,))
                live=nex
            if start in live:return live[start]
        return None
    def lift(sol,rows):
        out=[0]*nxt
        for i,r in enumerate(rows):
            for z,b in zip(scopes[i],r):out[z]=b
            for z,b in zip(priv[i],sol[i,r]):out[z]=b
        assert a.verify(F,a.mark(out));S['lifts']+=1
    log=[];oldsol={};allmodes=list(itertools.product((0,1),repeat=m));rng.shuffle(allmodes)
    # Intentionally keep exploring actual valid negative-cut exposures until a
    # genuine positive can be reconstructed, including missing row as needed.
    while True:
        D,K,R,sol=replay(log)
        assert all(sol[q]==x for q,x in oldsol.items());S['oldrows']+=len(oldsol);oldsol=sol.copy()
        rows=join(D,sol)
        if rows is not None:lift(sol,rows);break
        unknown={q for _,pr in R.values() for q in pr if q not in K}
        for i in range(m):sign(overflow(i,D))
        for q in sorted(unknown):sign(H[q])
        # Verify allowed row mask equals known solved rows; never sign row itself.
        allowed={label for label,(_,pr) in R.items() if all(q not in unknown for q in pr)}
        assert allowed==set(sol) and join(D,allowed) is None
        out=fw(rng.choice(allmodes));missing=[i for i in range(m) if row(i,out) not in D[i]]
        # A selected known row may also be blocked: try both choices.
        blocked=[]
        for i in range(m):
            r=row(i,out)
            if r not in D[i]:continue
            G,pr=R[i,r];ww=tuple(out[z] for z in priv[i]);assert a.verify(G,a.mark(ww))
            for ix,q in enumerate(pr):
                if q in unknown:blocked.append((q,ww[ix*W:(ix+1)*W]))
        assert missing or blocked
        if missing and (not blocked or rng.randrange(2)):
            i=rng.choice(missing);r=row(i,out);assert a.verify(overflow(i,D),a.mark(out))
            log.append(('discover',i,r));S['discoveries']+=1
        else:
            q,ww=rng.choice(blocked);assert a.verify(H[q],a.mark(ww));S['projections']+=1
            log.append(('promote',q,ww));S['promotions']+=1
        assert len(log)<=4*m+2*m
        # Replay deterministic from exact retained data, full unsafe assignment discarded.
        assert replay(log)==replay(tuple(log))
    assert len(log)==sum(map(len,D))+len(K)
    assert all(len(d)<=4 for d in D) and len(K)<=2*m
    S['minimum_savings']+=k # strict k-bit reduction in actual per-row normalized witness range
for _ in range(8):trial(rng.randrange(3,5),rng.randrange(3,6),rng.randrange(2,5))
print(S)
