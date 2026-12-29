from pathlib import Path
import importlib.util,sys,itertools,random,os
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1885)
def rawcheck(F,w):
    return all(any(w[v]==b for v,b in c) for c in raw.parse(F))
def make(C):
    C=tuple(C);F=raw.encode(C);assert raw.parse(F)==C
    return F
def restrict(F,w,i):
    assert w[i]==1
    return make(raw.parse(F)+tuple(((j,w[j]),) for j in range(i))+(((i,0),),))
def less(F,w):
    n=len(w);C=list(raw.parse(F))
    C.append(tuple((n+i,1) for i in range(n)))
    for i,b in enumerate(w):
        if b==0:C.append(((n+i,0),));continue
        C.append(((n+i,0),(i,0)))
        C.extend(((n+i,0),(j,w[j])) for j in range(i))
    return make(C)
def fallback(G,n):
    return make(tuple(((0,1),)+tuple((v+1,b) for v,b in c) for c in raw.parse(G))+
                tuple(((0,0),(j+1,0)) for j in range(n)))
def A(n):return itertools.product((0,1),repeat=n)
def solve(F,n):return next((w for w in A(n) if rawcheck(F,w)),None)
key=Ed25519PrivateKey.generate();master=Ed25519PrivateKey.generate()
log={};count=0
def pack(*xs):return b''.join(len(x).to_bytes(4,'big')+x for x in xs)
def childmsg(H,R):return pack(b'child',bytes(H),R)
def reflmsg(H,R,s):return pack(b'reflection fixture',bytes(H),R,s)
def sign(H,record=True):
    global count
    R=os.urandom(16);s=key.sign(childmsg(H,R));m=master.sign(reflmsg(H,R,s))
    if record:log[(H,R)]=count;count+=1
    return R,s,m
def verify(H,t):
    R,s,m=t;key.public_key().verify(s,childmsg(H,R));master.public_key().verify(m,reflmsg(H,R,s))
def issue_less(F,w,tokens):
    assert rawcheck(F,w)
    for i,b in enumerate(w):
        if b:
            B=restrict(F,w,i); t=tokens[i];verify(B,t)
            if (B,t[0]) not in log:raise ValueError('unissued exact message')
    H=less(F,w);t=sign(H);idx=log[(H,t[0])]
    assert all(log[(restrict(F,w,i),r[0])]<idx for i,r in tokens.items())
    return H,t
fixtures=prefix=projections=lifts=fbs=mins=reject=0
for n in range(1,5):
    for _ in range(40):
        # Actual raw clauses, include a legal variable roster in tautologies.
        clauses=[((j,0),(j,1)) for j in range(n)]
        clauses += [tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,5))]
        G=make(clauses);fixtures+=1
        F=fallback(G,n);wstar=(1,)+(0,)*n
        assert rawcheck(F,wstar)
        Hstar=less(F,wstar)
        for x in A(n):
            assert rawcheck(F,(0,)+x)==rawcheck(G,x)
            # exact projected comparator lift for smaller G witnesses
            z=(0,)+x
            eta=z+(1,)+(0,)*n
            assert rawcheck(Hstar,eta)==rawcheck(G,x)
            fbs+=1
        for w in A(n):
            H=less(G,w)
            B={i:restrict(G,w,i) for i,b in enumerate(w) if b}
            prefix+=len(B)
            for z in A(n):
                branch=[i for i,Bi in B.items() if rawcheck(Bi,z)]
                assert bool(branch)==(z<w and rawcheck(G,z))
                assert len(branch)<=1
                if branch:
                    i=branch[0];eta=z+tuple(int(j==i) for j in range(n))
                    assert rawcheck(H,eta);lifts+=1
            for eta in A(2*n):
                if rawcheck(H,eta):
                    z=eta[:n];i=next(i for i,b in enumerate(eta[n:]) if b)
                    assert rawcheck(B[i],z);projections+=1
        w=solve(G,n)
        if w is not None:
            tokens={i:sign(restrict(G,w,i)) for i,b in enumerate(w) if b}
            for i in tokens:assert solve(restrict(G,w,i),n) is None
            if tokens:
                bad=dict(tokens);i=next(iter(bad));bad[i]=sign(restrict(G,w,i),False)
                try:issue_less(G,w,bad)
                except ValueError:reject+=1
                else:raise AssertionError('post-sign forged log entry accepted')
            H,t=issue_less(G,w,tokens);assert solve(H,2*n) is None
            verify(H,t);mins+=1
        else:
            # direct G negative authorizes the single fallback prefix transport
            B=restrict(F,wstar,0);assert solve(B,n+1) is None
            p=sign(B); H,t=issue_less(F,wstar,{0:p})
            assert solve(H,2*(n+1)) is None
            mins+=1
print(f'{fixtures} marked raw CNFs; {prefix} prefix queries; {lifts} true lifts; {projections} comparator projections')
print(f'{fbs} fallback equivalence checks; {mins} certified MIN fixtures; {count} genuine signed issued records; {reject} unissued pre-parent signature rejections')
print('Real signatures test literal fixture messages, not production K checker or standard global safety.')
