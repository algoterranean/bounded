"""Actual canonical raw guarded compound / unique-OWP / index-first selector.
Signed prefix literals are ambient SAT, as in noninitial repair, and genuine
ambient counterexamples project to the exact old signed message. Finite controls
do not implement the model-theoretic ultrapower or a production OWP.
"""
from pathlib import Path
import importlib.util,sys,itertools,random,json
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('raw1891',p)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1891);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
S=dict(fixtures=0,compound_neg=0,compound_min=0,base_min=0,sel_min=0,
       actual_raw_bits=0,actual_less_bits=0,proof_bits=0,mask_checks=0,
       actual_lifts=0,ambient_counterexamples=0,signature_checks=0,
       first_switch_checks=0,wrong_proofs_rejected=0)
W=6
def truthclauses(ids,accept):
    assert len(ids)==len(set(ids))
    return tuple(tuple((i,1-b) for i,b in zip(ids,v)) for v in itertools.product((0,1),repeat=len(ids)) if not accept(v))
def G(y):
    # toy permutation x->x xor 5 on 3-bit strings, plus uniquely fixed
    # checked output gate bits; real compiled G has same uniqueness property.
    C=[]
    for j in range(3):
        C+=truthclauses((j,3+j),lambda v,j=j:(v[0]^((5>>j)&1))==v[1])
        C.append(((3+j,(y>>j)&1),))
    return a.encode(tuple(C))
def gw(y):
    x=y^5;w=tuple((x>>j)&1 for j in range(3))+tuple((y>>j)&1 for j in range(3))
    assert a.verify(G(y),a.mark(w));return w
def less(F,w):
    n=len(w);C=list(a.parse(F));ss=range(n,2*n);C.append(tuple((s,1) for s in ss))
    for i,s in enumerate(ss):
        if w[i]==0:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        C.extend(((s,0),(j,w[j])) for j in range(i))
    if n:C.append(((2*n-1,0),(2*n-1,1)))
    L=a.encode(tuple(C));assert a.width(a.parse(L))==2*n
    return L
def llift(F,w,z):
    assert z<w and a.verify(F,a.mark(z));i=next(j for j in range(len(w)) if z[j]!=w[j])
    L=less(F,w);u=a.mark(z+tuple(int(j==i) for j in range(len(w))))
    assert a.verify(L,u);return L,u
def sig(y):
    r=sk.sign(bytes(G(y)));pk.verify(r,bytes(G(y)));return r.hex()
def check_sig(y,h):
    try:pk.verify(bytes.fromhex(h),bytes(G(y)));S['signature_checks']+=1;return True
    except Exception:return False
def op(k,u,v):
    return int((u and v) if k=='and' else (u or v))
def evalg(s,gates):
    z=list(s)
    for k,i,j in gates:
        assert k in ('and','or') and 0<=i<len(z) and 0<=j<len(z)
        z.append(op(k,z[i],z[j]))
    return tuple(z[len(s):]),z[-1]
def C(meta):
    ys=meta['ys'];gates=meta['gates'];m=len(ys);assert m>0
    ofs=m
    cs=[]
    for i,y in enumerate(ys):
        start=ofs+i*W
        cs.extend(((i,0),)+tuple((start+j,b) for j,b in c) for c in a.parse(G(y)))
        cs.extend(((i,1),(start+j,0)) for j in range(W))
    def v(j):return j if j<m else m+m*W+j-m
    for t,(k,i,j) in enumerate(gates):
        assert 0<=i<m+t and 0<=j<m+t
        o=v(m+t);x=v(i);y=v(j)
        if x==y:cs.extend(truthclauses((x,o),lambda z:z[0]==z[1]))
        else:cs.extend(truthclauses((x,y,o),lambda z,k=k:z[2]==op(k,z[0],z[1])))
    cs.append(((v(m+len(gates)-1),1),))
    return a.encode(tuple(cs))
def wC(meta,s):
    ys=meta['ys'];gates=meta['gates'];g,yes=evalg(s,gates);assert yes
    w=tuple(s)+tuple(b for y,on in zip(ys,s) for b in (gw(y) if on else (0,)*W))+g
    assert a.verify(C(meta),a.mark(w));S['actual_lifts']+=1;return w
def minflags(meta,allowed):
    gates=meta['gates'];a0=list(allowed)
    if not evalg(a0,gates)[1]:return None
    # Stored current maximal compatible flag vector. One bit pin to zero
    # can only decrease gate output. If false, pin it to one instead.
    for i in range(len(a0)):
        old=tuple(a0);a0[i]=0
        if not evalg(a0,gates)[1]:
            assert old[i]==1;a0[i]=1
        assert evalg(a0,gates)[1];S['first_switch_checks']+=1
    return tuple(a0)
def SEL(ys):
    m=len(ys);r=max(1,(m-1).bit_length());flags=tuple(range(r,r+m));start=r+m
    cs=[tuple((f,1) for f in flags)]
    cs.extend(((f,0),(g,0)) for f,g in itertools.combinations(flags,2))
    for i,y in enumerate(ys):
        f=flags[i];idx=tuple((i>>j)&1 for j in reversed(range(r)))
        cs.extend(((f,0),(j,b)) for j,b in enumerate(idx))
        cs.extend(((f,0),)+tuple((start+j,b) for j,b in c) for c in a.parse(G(y)))
    return a.encode(tuple(cs))
def wSEL(ys,i):
    m=len(ys);r=max(1,(m-1).bit_length());w=tuple((i>>j)&1 for j in reversed(range(r)))+tuple(int(j==i) for j in range(m))+gw(ys[i])
    assert a.verify(SEL(ys),a.mark(w));S['actual_lifts']+=1;return w
# canonical serialized registered proof record, no external p or q-secret
def serial(obj):return json.dumps(obj,sort_keys=True,separators=(',',':')).encode()
def make(mode,meta,excl,w):
    return serial(dict(mode=mode,meta=meta,excl=[[i,h] for i,h in sorted(excl.items())],w=list(w) if w is not None else None))
def check(query,record):
    try:
        d=json.loads(record);assert serial(d)==record and set(d)=={'mode','meta','excl','w'}
        mode,meta,w=d['mode'],d['meta'],d['w'];w=None if w is None else tuple(w)
        X=dict(d['excl']);assert len(X)==len(d['excl']) and list(X)==sorted(X)
        ys=meta['ys'];assert ys and all(type(y)==int and 0<=y<8 for y in ys)
        for i,h in X.items():assert type(i)==int and 0<=i<len(ys) and check_sig(ys[i],h)
        mask=tuple(int(i not in X) for i in range(len(ys)))
        if mode=='unique':
            assert set(meta)=={'ys'} and len(ys)==1 and not X and w is not None
            F=G(ys[0]);assert a.verify(F,a.mark(w))
        elif mode=='sel':
            assert set(meta)=={'ys'};F=SEL(ys)
            chosen=next((i for i,x in enumerate(mask) if x),None)
            if chosen is None:assert w is None
            else:assert w is not None and a.verify(F,a.mark(w)) and int(''.join(map(str,w[:max(1,(len(ys)-1).bit_length())])),2)==chosen
        else:
            assert mode=='compound' and set(meta)=={'ys','gates'}
            F=C(meta);s=minflags(meta,mask)
            if s is None:assert w is None
            else:assert w is not None and a.verify(F,a.mark(w)) and w[:len(ys)]==s
        assert query==(F if w is None else less(F,w))
        assert len(record)*8 <= (256+len(query)+2)**8
        S['proof_bits']+=len(record)*8;return True
    except (AssertionError,ValueError,TypeError,KeyError,IndexError):return False
def project(query,record,z):
    # z is an ambient raw witness of the negative query. Any accepted
    # violation projects to one exactly signed base G, never a new signature.
    assert check(query,record) and a.verify(query,a.mark(z))
    d=json.loads(record);w=None if d['w'] is None else tuple(d['w'])
    meta=d['meta'];ys=meta['ys'];X=dict(d['excl']);mode=d['mode']
    if w is not None:
        z=z[:len(w)];assert z<w
    if mode=='unique':raise AssertionError('two unequal genuine unique base witnesses')
    if mode=='sel':
        r=max(1,(len(ys)-1).bit_length());i=int(''.join(map(str,z[:r])),2)
        assert i in X;u=z[r+len(ys):]
        assert a.verify(G(ys[i]),a.mark(u)) and check_sig(ys[i],X[i])
        S['ambient_counterexamples']+=1;return
    assert mode=='compound'
    m=len(ys);ss=z[:m];i=next(i for i,b in enumerate(ss) if b and i in X)
    u=z[m+i*W:m+(i+1)*W]
    assert a.verify(G(ys[i]),a.mark(u)) and check_sig(ys[i],X[i])
    S['ambient_counterexamples']+=1
def fixture(n,k):
    ys=rng.sample(range(8),n);P={i:sig(y) for i,y in enumerate(ys[:k])}
    # Repaired explicit pack: only prefix sigs and suffix seeds (toy seed
    # reconstruction from public y here is not used as a security premise).
    S['fixtures']+=1
    for i in range(k,n):
        F=G(ys[i]);w=gw(ys[i]);rec=make('unique',{'ys':[ys[i]]},{},w);L=less(F,w)
        assert check(L,rec);S['base_min']+=1
    F=SEL(ys);w=wSEL(ys,k) if k<n else None
    rec=make('sel',{'ys':ys},P,w);L=F if w is None else less(F,w)
    assert check(L,rec);S['sel_min']+=int(w is not None)
    for i in range(k):
        z=wSEL(ys,i);uu=z if w is None else a.unmark(llift(F,w,z)[1]);project(L,rec,uu)
    # Many arbitrary represented compound rosters with repeat occurrences,
    # DAG sharing, arbitrary AND/OR nesting, and variable status masks.
    for _ in range(7):
        idx=[rng.randrange(n) for i in range(rng.randrange(2,7))];m=len(idx)
        gate=[]
        for j in range(rng.randrange(1,6)):
            gate.append([rng.choice(['and','or']),rng.randrange(m+j),rng.randrange(m+j)])
        meta={'ys':[ys[i] for i in idx],'gates':gate}
        X={j:P[i] for j,i in enumerate(idx) if i in P}
        F=C(meta);mask=tuple(int(j not in X) for j in range(m))
        genuine=[s for s in itertools.product((0,1),repeat=m) if evalg(s,gate)[1]]
        feas=[s for s in genuine if all(x<=b for x,b in zip(s,mask))]
        ss=minflags(meta,mask);assert ss==(min(feas) if feas else None)
        S['mask_checks']+=1;w=None if ss is None else wC(meta,ss)
        rec=make('compound',meta,X,w);L=F if w is None else less(F,w)
        assert check(L,rec);S['actual_raw_bits']+=len(F);S['actual_less_bits']+=len(L) if w is not None else 0
        S['compound_neg']+=int(w is None);S['compound_min']+=int(w is not None)
        for s in genuine:
            z=wC(meta,s)
            if w is not None and not z<w:continue
            u=z if w is None else a.unmark(llift(F,w,z)[1]);project(L,rec,u)
        # Reject metadata/padded witness mismatches and malformed cap fields.
        bad=make('compound',meta,X,None if w is not None else (0,)*a.width(a.parse(F)))
        assert not check(L,bad);S['wrong_proofs_rejected']+=1
for n,k in [(3,1),(4,2),(5,3),(6,4),(7,6),(8,8)]:
    fixture(n,k)
print(S)
