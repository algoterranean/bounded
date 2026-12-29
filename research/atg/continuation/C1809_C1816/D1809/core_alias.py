"""Actual deterministic marked-CNF component core with two-way witness maps."""
from pathlib import Path
import importlib.util,sys,itertools,random,hashlib
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
P=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
s=importlib.util.spec_from_file_location("d1809pinned",P)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
EMPTY=A.encode(((),))
def norm_clauses(cs):
    out=set()
    for C in cs:
        D=tuple(sorted(set(C)))
        if any((i,1-b) in D for i,b in D):continue
        out.add(D)
    return tuple(sorted(out))
def can_map(cs,ids,cap):
    v=len(ids);fat=1
    for i in range(1,v+1):
        fat*=i
        if fat>cap:break
    perms=itertools.permutations(range(v)) if fat<=cap else (tuple(range(v)),)
    best=None;bm=None
    for p in perms:
        m=dict(zip(ids,p));c=norm_clauses(tuple(tuple((m[i],b) for i,b in C) for C in cs))
        if best is None or c<best:best,bm=c,m
    return best,bm
def core(F,n=8,a=2):
    cs=A.parse(F)
    if cs is None:return None
    width=A.width(cs);cs=norm_clauses(cs);fixed={}
    while True:
        if () in cs:return EMPTY,{"unsat":True,"width":width}
        units={}
        for C in cs:
            if len(C)==1:
                i,b=C[0]
                if i in units and units[i]!=b:return EMPTY,{"unsat":True,"width":width}
                units[i]=b
        if not units:
            pol={}
            for C in cs:
                for i,b in C:pol.setdefault(i,set()).add(b)
            units={i:next(iter(bs)) for i,bs in pol.items() if len(bs)==1}
        if not units:break
        assert not set(units)&set(fixed);fixed.update(units)
        cs=norm_clauses(tuple(tuple((i,b) for i,b in C if i not in units)
                              for C in cs if not any(i in units and units[i]==b for i,b in C)))
    # Variable incidence components, order irrelevant after canonical sort.
    adj={}
    for C in cs:
        ids={i for i,b in C}
        for i in ids:adj.setdefault(i,set()).update(ids)
    todo=set(adj);comps=[]
    while todo:
        seed=min(todo);part={seed};stack=[seed]
        while stack:
            i=stack.pop()
            for j in adj[i]-part:part.add(j);stack.append(j)
        todo-=part
        c=tuple(C for C in cs if C and C[0][0] in part)
        k,m=can_map(c,sorted(part),(n+2)**a)
        comps.append((k,m))
    keys=sorted(set(k for k,m in comps));off={};rows=[];o=0
    for k in keys:
        off[k]=o;rows.extend(tuple((i+o,b) for i,b in C) for C in k)
        o+=max((i for C in k for i,b in C),default=-1)+1
    return A.encode(tuple(rows)),{"unsat":False,"width":width,"fixed":fixed,"comps":comps,"off":off,"core_width":o}
def forward(F,w,C,M):
    assert A.verify(F,w) and not M["unsat"]
    u=A.unmark(w);out=[0]*M["core_width"];seen=set()
    for k,m in M["comps"]:
        if k in seen:continue
        seen.add(k)
        for i,j in m.items():out[M["off"][k]+j]=u[i]
    res=A.mark(tuple(out));assert A.verify(C,res);return res
def backward(F,w,C,M):
    assert A.verify(C,w) and not M["unsat"]
    u=A.unmark(w);out=[0]*M["width"]
    for i,b in M["fixed"].items():out[i]=b
    for k,m in M["comps"]:
        for i,j in m.items():out[i]=u[M["off"][k]+j]
    res=A.mark(tuple(out));assert A.verify(F,res);return res
def witnesses(F):
    return [A.mark(w) for w in itertools.product((0,1),repeat=A.width(A.parse(F))) if A.verify(F,A.mark(w))]
# XOR component with no units/pures; many aliases, arbitrary variable permutations/duplication.
base=(((0,1),(1,1)),((0,0),(1,0)))
C0,_=core(A.encode(base))
rng=random.Random(1809);alias=lifted=projected=0
pk0=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=pk0.public_key()
nonce=hashlib.sha256(b"fixture core nonce").digest()
def message(C):return len(C).to_bytes(8,"big")+bytes(C)+nonce
sig=pk0.sign(message(C0))
for reps in (1,2,5,12,20):
    for _ in range(4):
        ids=rng.sample(range(200),2*reps+5);cs=[]
        for j in range(reps):
            ren={0:ids[2*j],1:ids[2*j+1]}
            for clause in base:
                D=[(ren[i],b) for i,b in clause];rng.shuffle(D)
                cs.append(tuple(D));cs.append(tuple(D)+(D[0],))
        # Irrelevant arbitrary tautological/pure/forced metadata.
        for i in ids[-5:]:cs.extend((((i,1),(i,0)),((i,1),)))
        rng.shuffle(cs);F=A.encode(tuple(cs));C,M=core(F)
        assert C==C0;pk.verify(sig,message(C));alias+=1
        for w in witnesses(C):
            back=backward(F,w,C,M);lifted+=1
            forward(F,back,C,M);projected+=1
# Whole unsat through actual UP; core empty clause.
U=A.encode((((0,1),),((0,0),(1,1)),((1,0),)))
assert core(U)[0]==EMPTY
# Residual unsat component remains nontrivial, repeated copies dedup.
uns=tuple(tuple((i,b) for i,b in enumerate(a)) for a in itertools.product((0,1),repeat=2))
C,_=core(A.encode(uns));assert C!=EMPTY and not witnesses(C)
# Exhaustive truth and both transports on actual random small raw words.
randoms=fw=bw=0
for _ in range(120):
    C0s=[]
    for j in range(rng.randrange(9)):
        C0s.append(tuple((rng.randrange(4),rng.randrange(2)) for _ in range(rng.randrange(5))))
    F=A.encode(tuple(C0s));C,M=core(F)
    W=witnesses(F);V=witnesses(C);assert bool(W)==bool(V)
    for w in W:forward(F,w,C,M);fw+=1
    for w in V:backward(F,w,C,M);bw+=1
    randoms+=1
print(dict(actual_alias_cases=alias,single_core_signature_reused=alias,alias_lifts=lifted,
           alias_projections=projected,random_raw_truth_cases=randoms,random_forward=fw,random_backward=bw,
           unsat_propagation_and_duplicate_components=True))
def component_keys(F):
    C,M=core(F)
    if M["unsat"]:return (EMPTY,),M
    return tuple(A.encode(k) for k in sorted(M["off"])),M
def verify_component(F,G,r,s):
    keys,M=component_keys(F)
    if G not in keys:return False
    try:pk.verify(s,len(G).to_bytes(8,"big")+bytes(G)+r);return True
    except Exception:return False
def project_component(F,w,G):
    C,M=core(F);wc=forward(F,w,C,M)
    k=tuple(A.parse(G));o=M["off"][k];l=A.width(k)
    v=A.mark(tuple(A.unmark(wc)[o:o+l]));assert A.verify(G,v);return v
def lift_components(F,values):
    C,M=core(F);assert not M["unsat"]
    out=[0]*M["core_width"]
    for k,o in M["off"].items():
        G=A.encode(k);w=values[G];assert A.verify(G,w)
        for i,b in enumerate(A.unmark(w)):out[o+i]=b
    return backward(F,A.mark(tuple(out)),C,M)
eq2=(((0,0),(1,1)),((0,1),(1,0)))
eq3=eq2+(((1,0),(2,1)),((1,1),(2,0)))
shapes=(base,eq2,eq3)
bank={};allcores=set();positives={};compchecks=0;combined=0
for mask in range(8):
    cs=[];offset=0
    for i,K in enumerate(shapes):
        if not (mask>>i)&1:continue
        # arbitrary repeated copies with disjoint variable names
        W=max(j for C in K for j,b in C)+1
        for rep in range(1,4):
            cs.extend(tuple((j+offset,b) for j,b in C) for C in K);offset+=W
    F=A.encode(tuple(cs));C,M=core(F);allcores.add(C);keys,_=component_keys(F)
    for G in keys:
        if G not in bank:
            r=hashlib.sha256(bytes(G)).digest();sg=pk0.sign(len(G).to_bytes(8,"big")+bytes(G)+r)
            bank[G]=(r,sg);positives[G]=witnesses(G)[0]
        r,sg=bank[G];assert verify_component(F,G,r,sg)
    w=lift_components(F,positives);assert A.verify(F,w);combined+=1
    for G in keys:
        assert A.verify(G,project_component(F,w,G));compchecks+=1
assert len(allcores)==8 and len(bank)==3
print(dict(whole_core_variants=len(allcores),component_cache_keys=len(bank),component_signature_memberships=compchecks,
           combined_positive_witness_lifts=combined,component_unsafe_projections=compchecks))
