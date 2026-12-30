from pathlib import Path
import importlib.util,sys,itertools,random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('raw1878',p)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1878);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
S=dict(fixtures=0,rawbits=0,projected_rows=0,signature_checks=0,discoveries=0,atoms=0,lifts=0,replay_checks=0,rank_checks=0,overflow_exclusions=0,max_d=0,max_s=0)
def rank(xs):
    B={}
    for x in xs:
        while x:
            j=x.bit_length()-1
            if j in B:x^=B[j]
            else:B[j]=x;break
    return len(B)
def ker(A,n):
    B={}
    for x in A:
        while x:
            j=x.bit_length()-1
            if j in B:x^=B[j]
            else:B[j]=x;break
    out=[]
    for q in range(n):
        if q in B:continue
        x=1<<q
        for j,y in sorted(B.items()):
            if (x&y).bit_count()%2:x^=1<<j
        out.append(x)
    assert all((x&y).bit_count()%2==0 for x in out for y in A)
    return out
def parity(vs):
    return tuple(tuple((j,1-b) for j,b in zip(vs,bits)) for bits in itertools.product((0,1),repeat=len(vs)) if sum(bits)%2)
def sign(F):
    msg=len(F).to_bytes(8,'big')+bytes(F)+rng.randbytes(24)
    sig=sk.sign(msg);pk.verify(sig,msg);S['signature_checks']+=1
def trial(m,w,k):
    # F's declared boundary: shared mode 0 and each scope's private-to-scope
    # noise bits and parity wire gates. Two guarded independent hard blocks.
    W=k+3;H={};hc={}
    for tag,b in itertools.product((0,1),repeat=2):
        cs=(((0,tag),),((1,b),))+parity((2,3,W-1))+tuple(((q,0),(q,1)) for q in range(4,W-1))
        hc[tag,b]=cs;H[tag,b]=a.encode(cs)
    def atom(q):
        tag,b=q;free=tuple(rng.randrange(2) for _ in range(k))
        out=(tag,b)+free+(free[0]^free[1],);assert a.verify(H[q],a.mark(out));return out
    X=[];Y=[];P=[];sc=[];phis=[];groups=[];nxt=1
    for i in range(m):
        xi=tuple(range(nxt,nxt+w));nxt+=w;yi=tuple(range(nxt,nxt+w-1));nxt+=w-1;X.append(xi);Y.append(yi);sc.append((0,)+xi+yi)
        cs=[];prv=xi[0]
        for j in range(1,w):
            c=parity((prv,xi[j],yi[j-1]));cs.extend(c);groups.append((i,(prv,xi[j],yi[j-1]),c));prv=yi[j-1]
        phis.append(cs)
    N=nxt
    for i in range(m):
        p=tuple(range(nxt,nxt+2*W));nxt+=2*W;P.append(p)
        for tag,v in ((0,0),(1,Y[i][-1])):
            for b in (0,1):
                phis[i].extend(((v,1-b),)+tuple((p[tag*W+j],s) for j,s in c) for c in hc[tag,b])
    Fcs=tuple(c for f in phis for c in f);F=a.encode(Fcs);assert a.parse(F)==Fcs
    S['fixtures']+=1;S['rawbits']+=len(F)
    K=ker([sum(1<<j for j in v) for i,v,c in groups if c==parity(v) and all(z in phis[i] for z in c)],N)
    assert len(K)==1+m*w
    # Real leaf coefficients derived by actual projected basis rank. Compatibility
    # syndrome is one-hot difference against factor 0 on shared mode.
    Avec=[(1<<(m-1))-1]+[1<<(i-1) for i in range(1,m)]
    target=0
    for i in range(m):
        d=rank(sum(((v>>j)&1)<<q for q,j in enumerate(sc[i])) for v in K)
        profile_rank=rank(((v&1)<<1)+((v>>Y[i][-1])&1) for v in K)
        cols=[Avec[i]*(v&1) for v in K];Ar=rank(cols);other=rank(Avec[j] for j in range(m) if j!=i)
        lam=Ar+other-rank(Avec)
        assert d==w+1 and profile_rank==2 and lam==Ar==1
        S['rank_checks']+=1;S['max_d']=max(S['max_d'],d);S['max_s']=max(S['max_s'],profile_rank)
    def boundary(i,mode,noise):
        v=[mode]+list(noise);pr=noise[0];pv=[]
        for bit in noise[1:]:pr^=bit;pv.append(pr)
        return tuple(v+pv)
    def profile(i,r):return (r[0],r[-1])
    def rep(i,q):return boundary(i,q[0],(q[1],)+(0,)*(w-1))
    def residual(i,r):
        b=dict(zip(sc[i],r));loc={x:q for q,x in enumerate(P[i])}
        cs=tuple(tuple((loc[x],s) for x,s in c if x not in b) for c in phis[i] if not any(x in b and b[x]==s for x,s in c))
        return cs
    # Exhaustively validate quotient normalization on each local syntactic affine
    # row family (oracle only, teacher never enumerates these rows).
    for i in range(m):
        for mode in (0,1):
            for noise in itertools.product((0,1),repeat=w):
                r=boundary(i,mode,noise);q=profile(i,r);rr=rep(i,q);assert profile(i,rr)==q
                expect=hc[0,q[0]]+tuple(tuple((j+W,s) for j,s in c) for c in hc[1,q[1]])
                assert residual(i,r)==residual(i,rr)==expect;S['projected_rows']+=1
    def fw():
        mode=rng.randrange(2);out=[0]*nxt
        for i in range(m):
            r=boundary(i,mode,tuple(rng.randrange(2) for _ in range(w)))
            for j,b in zip(sc[i],r):out[j]=b
            q=profile(i,r)
            for j,b in zip(P[i],atom((0,q[0]))+atom((1,q[1]))):out[j]=b
        assert a.verify(F,a.mark(out));return tuple(out)
    def overflow(i,D):
        # Fresh actual parity gate definition for profile noise XOR, independent
        # of existing source parity wire. Exact exclusion of *classes*, not rows.
        gates=tuple(range(nxt,nxt+w-1));pr=X[i][0];cs=[]
        for j in range(1,w):
            cs.extend(parity((pr,X[i][j],gates[j-1])));pr=gates[j-1]
        G=a.encode(Fcs+tuple(cs)+tuple(((0,1-q[0]),(gates[-1],1-q[1])) for q in sorted(D[i])))
        def extend(out):
            pr=out[X[i][0]];ext=[]
            for v in X[i][1:]:pr^=out[v];ext.append(pr)
            return out+tuple(ext)
        return G,extend
    def replay(log):
        D=[set() for _ in range(m)];K={};R={}
        for act,i,x in log:
            if act=='d':
                assert x not in D[i];D[i].add(x)
                G=a.encode(residual(i,rep(i,x)));R[i,x]=(G,((0,x[0]),(1,x[1])))
            else:
                assert i not in K and any(i in pr for _,pr in R.values())
                assert a.verify(H[i],a.mark(x));K[i]=x
        sol={}
        for key,(G,pr) in R.items():
            if all(q in K for q in pr):
                sol[key]=K[pr[0]]+K[pr[1]];assert a.verify(G,a.mark(sol[key]))
        S['replay_checks']+=1;return D,K,R,sol
    def join(D,sol):
        # In this concrete shared-mode system only contribution syndrome per
        # factor matters; all chosen q must share mode, parity may differ.
        for mode in (0,1):
            rows=[next((q for q in sorted(D[i]) if q[0]==mode and (i,q) in sol),None) for i in range(m)]
            if all(q is not None for q in rows):
                y=0
                for i,q in enumerate(rows):y^=Avec[i]*q[0]
                assert y==target;return rows
        return None
    log=[];old={};cache={}
    while True:
        D,K,R,sol=replay(log);assert all(sol[q]==v for q,v in old.items());old=sol.copy()
        rows=join(D,sol)
        if rows is not None:
            out=[0]*nxt
            for i,q in enumerate(rows):
                for j,b in zip(sc[i],rep(i,q)):out[j]=b
                for j,b in zip(P[i],sol[i,q]):out[j]=b
            assert a.verify(F,a.mark(out));S['lifts']+=1;break
        unknown={q for _,pr in R.values() for q in pr if q not in K}
        assert join(D,{key for key,(_,pr) in R.items() if all(q not in unknown for q in pr)}) is None
        for i in range(m):
            lab=(i,tuple(sorted(D[i])))
            if lab not in cache:cache[lab]=overflow(i,D)
            sign(cache[lab][0])
        for q in sorted(unknown):sign(H[q])
        out=fw();missing=[];blocked=[]
        for i in range(m):
            r=tuple(out[j] for j in sc[i]);q=profile(i,r)
            G,extend=cache[i,tuple(sorted(D[i]))]
            assert a.verify(G,a.mark(extend(out)))==(q not in D[i]);S['overflow_exclusions']+=1
            if q not in D[i]:missing.append((i,q));continue
            ww=tuple(out[j] for j in P[i]);rg,pr=R[i,q];assert a.verify(rg,a.mark(ww))
            for j,key in enumerate(pr):
                if key in unknown:blocked.append((key,ww[j*W:(j+1)*W]))
        assert missing or blocked
        if missing and (not blocked or rng.randrange(2)):
            i,q=rng.choice(missing);log.append(('d',i,q));S['discoveries']+=1
        else:
            key,z=rng.choice(blocked);assert a.verify(H[key],a.mark(z));log.append(('a',key,z));S['atoms']+=1
        assert len(log)<=4*m+4;assert replay(log)==replay(tuple(log))
for _ in range(6):trial(rng.randrange(3,5),rng.randrange(4,8),rng.randrange(2,5))
print(S)
