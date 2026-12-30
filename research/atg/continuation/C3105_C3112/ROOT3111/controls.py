"""Proof-bearing functional aliases in the actual historical raw CNF grammar."""
from pathlib import Path
from itertools import product
from random import Random
import contextlib, io, importlib.util
base=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location("gates3103",base/'C3097_C3104/ROOT3103/controls.py')
G=importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):spec.loader.exec_module(G)
N=G.N;Q=G.Q
H0=[(0,True),(0,False)]
H1=list(reversed(H0))
HS=H0+H0
HE=H0+[(0,True)]

def neg(l):return l[0],not l[1]
def rup(db,C):
    """Actual constructive unit/refutation relation (set semantics duplicates)."""
    S={neg(l) for l in C}
    if any(neg(l) in S for l in S):return ('opposite',[])
    steps=[]
    while True:
        change=False
        for i,c in enumerate(db):
            if any(l in S for l in c):continue
            free=set(l for l in c if neg(l) not in S)
            if not free:return ('conflict',steps+[i])
            if len(free)==1:
                u=next(iter(free))
                if u not in S:
                    steps.append((i,u));S.add(u);change=True
        if not change:return None

def replay_rup(db,C,trace):
    """Independent literal checker for the abstract Lean Refute constructors."""
    if trace is None:return False
    typ,steps=trace;S={neg(l) for l in C}
    if typ=='opposite':return not steps and any(neg(l) in S for l in S)
    if typ!='conflict' or not steps:return False
    for i,u in steps[:-1]:
        if not 0<=i<len(db) or u not in db[i] or not all(l==u or neg(l) in S for l in db[i]):return False
        S.add(u)
    i=steps[-1]
    return 0<=i<len(db) and all(neg(l) in S for l in db[i])

def gamma(n):
    b=tuple(map(int,bin(n+1)[2:]));return (0,)*(len(b)-1)+b

def payload(drop,proof):
    b=list(gamma(len(drop)))
    for i in drop:b+=gamma(i)
    b+=gamma(len(proof))
    for c in proof:
        b+=gamma(len(c))
        for v,s in c:b+=gamma(v)+(int(s),)
    return b

def read_payload(bits,body_count,fullwidth):
    p=0
    def nat():
        nonlocal p
        z=0
        while p<len(bits) and not bits[p]:p+=1;z+=1
        if p+z>=len(bits):raise ValueError
        n=0
        for x in bits[p:p+z+1]:n=2*n+int(x)
        p+=z+1
        return n-1
    def count():
        r=nat()
        if r>len(bits)-p:raise ValueError
        return r
    n=count();drop=[nat() for _ in range(n)]
    if sorted(set(drop))!=drop or any(i>=body_count for i in drop):raise ValueError
    proof=[]
    for _ in range(count()):
        c=[]
        for _ in range(count()):
            v=nat()
            if v>=fullwidth or p>=len(bits):raise ValueError
            c.append((v,bool(bits[p])));p+=1
        proof.append(c)
    if p!=len(bits):raise ValueError
    return drop,proof

def frame(body,drop,proof):
    return [HS]+[H1 if b else H0 for b in payload(drop,proof)]+[HE]+body

def normalize(raw):
    """A header-bearing raw formula is accepted only with explicit RUP checks.
    Malformed/bad proof-bearing headers use literal identity, never alias key."""
    F=G.parse(raw);identity=((0,)+tuple(raw),None)
    if F is None:return identity
    if F[:1]!=[HS]:
        key,d=G.normalize(raw)
        return key, (G.width(F),d,0) if d is not None else None
    p=1;bits=[]
    while p<len(F) and F[p] in (H0,H1):
        bits.append(int(F[p]==H1));p+=1
    if p>=len(F) or F[p]!=HE:return identity
    body=F[p+1:];fullwidth=G.width(F)
    try:drop,proof=read_payload(bits,len(body),fullwidth)
    except ValueError:return identity
    removed=set(drop);baseF=[c for i,c in enumerate(body) if i not in removed]
    db=list(baseF);tracecount=0
    for c in proof:
        tr=rup(db,c)
        if not replay_rup(db,c,tr):return identity
        tracecount+=len(tr[1]);db.append(c)
    if any(body[i] not in db for i in drop):return identity
    key,d=G.normalize(N.encode_formula(baseF))
    assert d is not None
    return key,(fullwidth,d,tracecount)

def project(desc,w):
    n,d,_=desc;assert len(w)==n
    return G.project(d,w[:d[0]])

def lift(desc,a):
    n,d,_=desc;w=G.lift(d,a)
    return w+[0]*(n-len(w))

def mk_alias(core,seed,extra=True):
    """OR gate feeds a genuinely constrained output, proved redundant by RUP."""
    rng=Random(seed);F=G.pad(core,rng,1+seed%4)
    z=G.width(F)+seed%2
    gates=G.gclauses(0,1,z,(0,1,1,1))
    for c in gates:F.insert(rng.randrange(len(F)+1),c)
    ob=[(z,True)];F.insert(rng.randrange(len(F)+1),ob)
    drop=[F.index(ob)]
    proof=[[(0,False),(z,True)],[(1,False),(z,True)],ob] if extra else [ob]
    return F,drop,proof,z

def packet(F,a):
    E=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*N.SCAN_D,1,5);dec=N.parse(E,5)
    q,tab=dec;m=N.Machine(F,5,q,lambda s,u,v:tab[N.scan_index(s,u,v)])
    rows=[Q.snap(m)];m.step();rows.append(Q.snap(m))
    z=Q.build(E,F,rows,3,a)
    assert Q.check_q(E,Q.mark(F),Q.mark([1]*3),Q.mark([]),z,dec)
    return z

if __name__=='__main__':
    core=[[(0,True),(1,True)]];key0=normalize(N.encode_formula(core))[0]
    checks=steps=bad=physical=0;records=[];maxraw=0
    for seed in range(12):
        F,drop,P,z=mk_alias(core,seed)
        # Without the proof, constrained gate is NOT peeled.
        assert G.normalize(N.encode_formula(F))[0]!=key0
        raw=N.encode_formula(frame(F,drop,P));key,d=normalize(raw)
        assert key==key0 and d is not None
        maxraw=max(maxraw,len(raw));steps+=d[2]
        for a in product(range(2),repeat=len(d[1][1])):
            w=lift(d,a)
            assert project(d,w)==list(a)
            assert N.raw_verify(raw,w)==N.raw_verify(key[1:],a);checks+=1
            # All actual satisfying padded assignments restrict to core.
            b=w[:];b[-1]^=1
            if N.raw_verify(raw,b):assert N.raw_verify(key[1:],project(d,b));checks+=1
        # Mutations of actual certificate: no intermediate RUP, invalid extra,
        # malformed metadata and incomplete proof (no target).
        variants=[frame(F,drop,[P[-1]]), frame(F,drop,[[(z,False)]]),
                  frame(F,drop,P[:-1]), frame(F,drop,P)]
        variants[-1]=variants[-1][:-1] if F[-1]!=P[-1] else frame(F,[len(F)+1],P)
        # Last raw truncation might incidentally remove generator constraint;
        # make the tested malformed proof deterministically invalid instead.
        variants[-1]=frame(F,[len(F)+1],P)
        for ff in variants:
            r=N.encode_formula(ff);assert normalize(r)==((0,)+r,None);bad+=1
        # An extra obligation allowing free new literals may be RUP tautology.
        # Full physical width exceeds retained base width, handled by zero fill.
        n=G.width(F)+2;C=[(n,True),(n,False)];FF=F+[C];D=drop+[len(F)]
        rr=N.encode_formula(frame(FF,D,P+[C]));kk,dd=normalize(rr);assert kk==key0
        w=lift(dd,[1,0]);assert len(w)==n+1 and N.raw_verify(rr,w);checks+=1
        if seed in (0,7):
            w=lift(d,[1,0]);r=packet(raw,w);records.append(r);physical+=1
            assert project(d,w)==[1,0]
            print('accepted actual Q',seed,'raw',len(raw),'width',len(w),'trace',len(r.trace),'checked unit/conflict steps',d[2])
    assert records[0].trace!=records[1].trace
    # Exhaust all two-variable clauses and assignments for a nontrivial
    # RUP database to independently check semantic soundness of every accepted result.
    F=[[(0,True),(1,True)],[(0,False),(1,True)]]
    L=[(i,s) for i in range(2) for s in (False,True)];sound=0
    for k in range(5):
        for c in product(L,repeat=k):
            tr=rup(F,c)
            if tr is None:continue
            assert replay_rup(F,c,tr)
            for a in product(range(2),repeat=2):
                if N.raw_verify(N.encode_formula(F),a):
                    assert any(a[v]==s for v,s in c);sound+=1
    print('actual proof-bearing aliases',12,'marked Val/project/lift checks',checks,'RUP replay events',steps,'invalid proof/index rejects',bad,'actual Q packets',physical,'exhaustive soundness checks',sound,'max raw bits',maxraw)
