"""Actual raw guarded toy preimage + same literal comparator fixtures; prefix sampler controls."""
from pathlib import Path
import importlib.util,sys,itertools,random,struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1940);sk=Ed25519PrivateKey.from_private_bytes(rng.randbytes(32));pk=sk.public_key()
def message(F):return b'G1940'+struct.pack('>I',len(F))+bytes(F)
def sign(F):return sk.sign(message(F))
def verify_sig(F,c):pk.verify(c,message(F));return True
def bits(n,v):return tuple((v>>(n-1-i))&1 for i in range(n))
def val(F,x):return P.verify(F,P.mark(tuple(x)))
def less(F,w):
    C=list(P.parse(F));b=P.unmark(w);n=len(b);C.append(tuple((n+i,1) for i in range(n)))
    for i in range(n):
        s=n+i
        if not b[i]:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        for j in range(i):C.append(((s,0),(j,b[j])))
    return P.encode(tuple(C))
def lift_less(F,w,z):
    x=P.unmark(z);y=P.unmark(w);i=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    assert x[:i]==y[:i] and x[i]==0 and y[i]==1
    v=P.mark(x+tuple(int(j==i) for j in range(len(x))))
    assert P.verify(less(F,w),v);return v

def uniform_sample(F,p,m):
    x=tuple(p)+tuple(rng.randrange(2) for _ in range(m-len(p)))
    return x if val(F,x) else None

def greedy(F,p,m,N):
    def sample(pref):
        for _ in range(N):
            x=uniform_sample(F,pref,m)
            if x is not None and x[:len(pref)]==tuple(pref):return x
        return None
    w=sample(p);assert w is not None
    prefix=tuple(p);trials=0
    while len(prefix)<m:
        i=len(prefix)
        if w[i]==0:prefix+=(0,);continue
        z=sample(prefix+(0,));trials+=1
        if z is not None:prefix+=(0,);w=z
        else:prefix+=(1,)
        assert w[:len(prefix)]==prefix and val(F,w)
    return w,trials

density=hidden=exposed=signatures=lex_tests=raw_valid=0
for b in (2,3,4,5):
    for free in (1,3):
        N=2**b;perm=list(range(N));rng.shuffle(perm);X=rng.randrange(N);Y=perm[X]
        # Actual raw truth-table preimage relation for a toy permutation.
        C=P.encode(tuple(tuple((i,1-z) for i,z in enumerate(bits(b,j))) for j in range(N) if perm[j]!=Y))
        assert P.width(P.parse(C))==b
        clauses=[((0,1),)+tuple((i+1,s) for i,s in cl) for cl in P.parse(C)]
        clauses += [((b+1+i,0),(b+1+i,1)) for i in range(free)]
        F=P.encode(tuple(clauses));m=1+b+free;assert P.width(P.parse(F))==m
        solutions=[x for x in itertools.product((0,1),repeat=m) if val(F,x)]
        assert len(solutions)==2**(m-1)+2**free and len(solutions)>=2**(m-1);density+=1;raw_valid+=len(solutions)
        expected=(1,)+(0,)*(m-1)
        got,trials=greedy(F,(1,),m,32);assert got==expected;lex_tests+=trials
        w=P.mark(got);L=less(F,w);sig=sign(L);assert verify_sig(L,sig);signatures+=1
        earlier=[z for z in solutions if z<got];assert len(earlier)==2**free
        for z in earlier:
            v=lift_less(F,w,P.mark(z));assert P.verify(L,v)
            raw=P.unmark(v)[:m];pre=raw[1:1+b];assert val(C,pre)
            index=sum(bit<<(b-1-i) for i,bit in enumerate(pre));assert perm[index]==Y;hidden+=1
        # Exposed true prior pivot immediately refutes fallback comparator.
        z=min(solutions);assert z[0]==0 and z[1:1+b]==bits(b,X)
        assert P.verify(L,lift_less(F,w,P.mark(z)));exposed+=1
# General small actual raw prefixes, independent exhaustive oracle certifies minimum prefix density.
fixtures=prefixes=greedy_calls=0
for _ in range(80):
    m=6;C=[]
    for j in range(rng.randrange(1,6)):
        vs=rng.sample(range(m),rng.randrange(1,4));C.append(tuple((v,rng.randrange(2)) for v in vs))
    C.append(((m-1,0),(m-1,1)));F=P.encode(tuple(C))
    W=[x for x in itertools.product((0,1),repeat=m) if val(F,x)]
    if not W:continue
    p=tuple(W[rng.randrange(len(W))][:rng.randrange(0,4)])
    B=[x for x in W if x[:len(p)]==p];assert B
    for k in range(len(p),m+1):
        for pref in {x[:k] for x in B}:
            count=sum(x[:k]==pref for x in B);assert count>0 and count/2**(m-k)>=1/64;prefixes+=1
    got,trials=greedy(F,p,m,1024);assert got==min(B) and val(F,got);fixtures+=1;greedy_calls+=trials
print(f'{density} actual half-dense guarded raw fixtures; {raw_valid} genuine full solutions; {hidden} actual earlier Less-to-preimage projections; {exposed} exposed-pivot comparator conflicts; {signatures} genuine comparator signatures')
print(f'{fixtures} arbitrary feasible-prefix sampler fixtures, {prefixes} independent exact prefix density controls, {greedy_calls+lex_tests} adaptive zero-prefix test blocks')
print('Toy permutation table is publicly invertible; controls check actual raw syntax/projections and sampling, not cryptographic security or full native compiler.')
