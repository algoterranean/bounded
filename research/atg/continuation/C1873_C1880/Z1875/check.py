"""Actual pinned raw shared-authorizer table with data-profile atlas.
All selected base certificates are real raw assignments; mode-conditioned
overflow and prerequisite actions are shared across profiles.
"""
from pathlib import Path
import importlib.util,sys,random,itertools
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1875);stats=dict(fixtures=0,rawbits=0,profiles=0,discoveries=0,solves=0,
    actual_rec_lifts=0,signatures=0,mask_checks=0,maskraw=0,source_solves=0,cross_profile_opposites=0)
def truthclauses(ids,accept):
    assert len(ids)==len(set(ids))
    return tuple(tuple((i,1-b) for i,b in zip(ids,v)) for v in itertools.product((0,1),repeat=len(ids)) if not accept(v))
def xor(ids,b=0):return truthclauses(ids,lambda v:sum(v)%2==b)
def rail(kind,children,t):
    if kind=='swap':p,n=children[0];return n,p
    if kind=='mux':return children[t]
    (p,n),(q,m)=children
    if kind=='or':return p or q,n and m
    if kind=='and':return p and q,n or m
    if kind=='totalor':return (p or q) and (p or n) and (q or m),n and m
    raise ValueError(kind)
def fixture(m,truth):
    # Each signed base record has two independent private atoms and a
    # globally forced nuisance bit; observed mode already in both scopes.
    # Raw width 6: mode,noise,x,y,z,w, actual sign fixed by public guard.
    bases={};factor={}
    for i in range(m):
        for s in (0,1):
            C0=(((1,0),),)+xor((0,2))+(((3,0),(3,1)),)
            C1=xor((0,4))+(((5,0),(5,1)),((1,0),(1,1)))
            if s!=truth[i]:C0+=((),)
            factor[i,s]=(C0,C1);bases[i,s]=a.encode(C0+C1)
    sc=(0,1);priv=((2,3),(4,5))
    # Node rails order (plus,minus); source sign '-' is s=0.
    nodes=[('base',()) for _ in range(m)]
    nodes += [('swap',(0,)),('totalor',(m,1)),('or',(2,3)),('and',(m+1,m+2)),('mux',(m+1,m+3))]
    r=len(nodes)-1
    flag=[(2*j,2*j+1) for j in range(len(nodes))]
    off={};N=2*len(nodes)
    for i in range(m):
        for s in (0,1):off[i,s]=N;N+=6
    mode_ids=[off[i,truth[i]] for i in range(m)];mode=mode_ids[0]
    C=[]
    for i in range(m):
        for s in (0,1):
            f=flag[i][1-s];start=off[i,s]
            C.extend(((f,0),)+tuple((v+start,b) for v,b in c) for c in a.parse(bases[i,s]))
            C.extend(((f,1),(start+j,0)) for j in range(6))
    # Exact verified source affine group on observed physical fields.
    for v in mode_ids[1:]:C.extend(xor((mode,v)))
    for j in range(m,len(nodes)):
        kind,ch=nodes[j]
        ids=flag[j]+tuple(x for k in ch for x in flag[k])+(mode,)
        def ok(v,kind=kind,ch=ch):
            p,n=v[:2];child=[tuple(v[2+2*k:4+2*k]) for k in range(len(ch))]
            P,Q=rail(kind,child,v[-1])
            return (not p or P) and (not n or Q)
        C.extend(truthclauses(ids,ok))
    raw={s:a.encode(tuple(C)+(((flag[r][1-s],1),),)) for s in (0,1)}
    assert all(a.parse(f) is not None for f in raw.values())
    stats['rawbits']+=sum(map(len,raw.values()))
    # Actual factor code only 1 bit (mode). noise is forced zero syntactically.
    assert all(((1,0),) in factor[i,s][0] for i,s in factor)
    # Exact profile envelope follows from actual checked XOR clauses.
    for v in mode_ids[1:]:assert all(c in C for c in xor((mode,v)))
    profiles=[0,1];stats['profiles']+=2
    D={key:[set(),set()] for key in bases};G={};P={}
    # A prerequisite key is exact raw predicate (not factor identity).
    def residual(key,j,c,pin=None):
        clauses=factor[key][j]+((((0,pin),),) if pin is not None and j==0 else ())
        fix={0:c,1:0};imap={v:k for k,v in enumerate(priv[j])}
        return a.encode(tuple(tuple((imap[v],b) for v,b in cl if v not in fix) for cl in clauses if not any(v in fix and fix[v]==b for v,b in cl)))
    def overflow(key,j,t):
        # Same row list shared across profiles. Unit profile pin for the
        # observed sign; unobserved polarity has no pin.
        exclusions=tuple(((0,1-c),(1,1)) for c in sorted(D[key][j]))
        pin=(((0,t),),) if key[1]==truth[key[0]] else ()
        return a.encode(a.parse(bases[key])+pin+exclusions)
    sk=Ed25519PrivateKey.generate();pk=sk.public_key()
    def sign(F):
        r=rng.randbytes(24);msg=bytes(F)+r;tok=sk.sign(msg);pk.verify(tok,msg);stats['signatures']+=1
    def baseword(key,c):
        assert key[1]==truth[key[0]]
        w=a.mark((c,0,c,rng.randrange(2),c,rng.randrange(2)))
        assert a.verify(bases[key],w);return w
    def join(key,t):
        allowed={t} if key[1]==truth[key[0]] else {0,1}
        for c in sorted(D[key][0]&D[key][1]&allowed):
            ks=[G[key,j,c] for j in range(2)]
            if all(k in P for k in ks):
                w=a.mark((c,0)+a.unmark(P[ks[0]])+a.unmark(P[ks[1]]))
                assert a.verify(bases[key],w);return w
    def lift_table(s,t,avail):
        rr=list(avail)
        for kind,ch in nodes[m:]:rr.append(rail(kind,[rr[k] for k in ch],t))
        # Nondefault observed field in inactive record impossible, so θ=1
        # requires its corresponding base sign actual record.
        mandatory=all(avail[i][1-truth[i]] for i in range(m)) if t else True
        if not mandatory or not rr[-1][1-s]:return None
        w=[0]*N
        for i,(p,n) in enumerate(rr):w[flag[i][0]]=int(p);w[flag[i][1]]=int(n)
        for i in range(m):
            for s0 in (0,1):
                if avail[i][1-s0]:
                    k=(i,s0);z=join(k,t)
                    assert z is not None
                    w[off[k]:off[k]+6]=a.unmark(z)
        assert all(w[v]==t for v in mode_ids)
        W=a.mark(w);assert a.verify(raw[s],W);stats['actual_rec_lifts']+=1;return W
    def availability(t):
        return [(join((i,1),t) is not None,join((i,0),t) is not None) for i in range(m)]
    # Independent full genuine tables for exposure, from actual known base
    # truth fixture. This is auditor only; teacher uses receipts.
    def oracle(s,t):
        rr=[(b==1,b==0) for b in truth]
        for kind,ch in nodes[m:]:rr.append(rail(kind,[rr[k] for k in ch],t))
        if not rr[r][1-s]:return None
        w=[0]*N
        for i,(p,n) in enumerate(rr):w[flag[i][0]]=int(p);w[flag[i][1]]=int(n)
        for i,b in enumerate(truth):w[off[i,b]:off[i,b]+6]=a.unmark(baseword((i,b),t))
        W=a.mark(w);assert a.verify(raw[s],W);return W
    possibilities=[(s,t) for s,t in itertools.product((0,1),profiles) if oracle(s,t)]
    if len({s for s,t in possibilities})==2:stats['cross_profile_opposites']+=1
    # Build both existential root polarities supported by actual source,
    # sharing dynamic state. Do NOT treat their coexistence as safe negation.
    for s in sorted({q for q,t in possibilities}):
        sign(raw[s]);fuel0=sum(len(d) for ds in D.values() for d in ds)+len(P)
        while True:
            if any(lift_table(s,t,availability(t)) is not None for t in profiles):break
            for (i,b),ds in D.items():
                for j in range(2):
                    for t in profiles:sign(overflow((i,b),j,t))
            for k in set(G.values())-set(P):sign(k)
            t=rng.choice([t for q,t in possibilities if q==s])
            W=oracle(s,t);assert W is not None
            candidates=[]
            for i,b in enumerate(truth):
                key=(i,b);word=a.mark(W[off[key]:off[key]+6])
                assert a.verify(bases[key],word)
                c=word[0]
                for j in range(2):
                    if c not in D[key][j]:candidates.append(('discover',key,j,c,word))
                    elif G[key,j,c] not in P:candidates.append(('solve',key,j,c,word))
            # If all active actual base records available then actual
            # root would already satisfy the compiled profile receipt.
            assert candidates
            op,key,j,c,w=rng.choice(candidates)
            if op=='discover':
                E=overflow(key,j,t);assert a.verify(E,w)
                D[key][j].add(c);G[key,j,c]=residual(key,j,c)
                assert not a.verify(overflow(key,j,t),w)
                # Pin would be satisfied and disappear after same actual row;
                # opposite pin would reject row, not create new keys.
                assert G[key,j,c]==residual(key,j,c,pin=t)
                stats['discoveries']+=1
            else:
                z=a.mark(tuple(w[v] for v in priv[j]));k=G[key,j,c]
                assert a.verify(k,z)
                P[k]=a.mark((c,0));assert a.verify(k,P[k]);stats['solves']+=1
            del W,w,candidates
            fuel=sum(len(d) for ds in D.values() for d in ds)+len(P)
            assert fuel==fuel0+1 and fuel<=8*m+4
            fuel0=fuel
        stats['source_solves']+=1
    # Audit exact actual table lifting on arbitrary available base masks,
    # including compulsory nondefault profiles. Enumerate candidate flags
    # on internal nodes only, compare monotone recurrence.
    for _ in range(40):
        t=rng.randrange(2)
        chosen=[rng.randrange(2) for i in range(m)]
        avail=[(bool(c and b),bool(c and not b)) for c,b in zip(chosen,truth)]
        rr=list(avail)
        for kind,ch in nodes[m:]:rr.append(rail(kind,[rr[k] for k in ch],t))
        for s in (0,1):
            expected=bool((not t or all(chosen)) and rr[-1][1-s])
            found=False
            for ff in itertools.product((0,1),repeat=2*(len(nodes)-m)):
                if not ff[-1-s]: # coordinates plus,minus: 1-s position; minus is last
                    continue
                rows=avail+[ff[k:k+2] for k in range(0,len(ff),2)]
                if t and not all(chosen):continue
                if all(all(not x or y for x,y in zip(rows[j],rail(kind,[rows[k] for k in ch],t)))
                       for j,(kind,ch) in enumerate(nodes[m:],m)):
                    found=True;break
            # Above ff selector: s=1 -> second-to-last plus; s=0 -> last minus.
            assert found==expected
            w=[0]*N
            for j,(p,n) in enumerate(rr):
                w[flag[j][0]]=int(p);w[flag[j][1]]=int(n)
            for i,(b,active) in enumerate(zip(truth,chosen)):
                if active:w[off[i,b]:off[i,b]+6]=a.unmark(baseword((i,b),t))
            # If theta=1 and unselected records are padded zero, the
            # declared profile may differ from the actual all-zero one.
            # Only check native raw table when actual observed bits equal
            # theta, or when they violate the raw affine group.
            actual=[w[v] for v in mode_ids]
            if all(x==t for x in actual) or len(set(actual))>1:
                assert a.verify(raw[s],a.mark(w))==expected
                stats['maskraw']+=1
            stats['mask_checks']+=1
    stats['fixtures']+=1
for m in (4,5,6,7,8,9):
    fixture(m,[rng.randrange(2) for _ in range(m)])
print(stats)
