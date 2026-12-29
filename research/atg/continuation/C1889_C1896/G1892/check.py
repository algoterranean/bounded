"""Toy actual signed-response policy with causal literal projectors.
Deliberate ambient conflicts (not OWF experiments) test descent exactly."""
from pathlib import Path
from itertools import product
import importlib.util,sys,random,struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1892)
def msg(F,nonce):return b'G1892-N'+struct.pack('>I',len(F))+bytes(F)+nonce
def lesser(F,w):
    C=list(P.parse(F));b=P.unmark(w);n=len(b);C.append(tuple((n+i,1) for i in range(n)))
    for i in range(n):
        s=n+i
        if not b[i]:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        for j in range(i):C.append(((s,0),(j,b[j])))
    return P.encode(tuple(C))
def fallback(G):
    C=P.parse(G);n=P.width(C)
    F=P.encode(tuple(((0,1),)+tuple((i+1,b) for i,b in c) for c in C)+tuple(((0,0),(i+1,0)) for i in range(n)))
    return F,P.mark((1,)+(0,)*n)
def less_lift(F,w,z):
    x=P.unmark(z);y=P.unmark(w)
    j=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    assert x[j]==0 and y[j]==1 and x[:j]==y[:j]
    v=P.mark(x+tuple(int(k==j) for k in range(len(x))))
    assert P.verify(lesser(F,w),v);return v

class Issuer:
    def __init__(self):
        self.sk=Ed25519PrivateKey.generate();self.pk=self.sk.public_key()
        self.log=[];self.memo={}
    def sign(self,F):
        nonce=rng.randbytes(16);return nonce+self.sk.sign(msg(F,nonce))
    def accepts(self,F,c):
        if P.parse(F) is None or len(c)!=80:return False
        try:self.pk.verify(c[16:],msg(F,c[:16]));return True
        except InvalidSignature:return False
    def issue(self,F,target=None,projection=None):
        c=self.sign(F); assert self.accepts(F,c) and 8*len(c)<=(256+len(F)+2)**2
        assert target is None or target<len(self.log)
        self.log.append((F,c,target,projection))
        return len(self.log)-1,c
    def demand(self,challenge,build):
        if challenge in self.memo:return self.memo[challenge],False
        d=build()
        self.memo[challenge]=d
        return d,True
    def descend(self,F,w,c):
        assert P.verify(F,w) and self.accepts(F,c)
        # Exact literal message is the EUF freshness key; any earlier issued
        # genuine signature (not necessarily identical nonce) suffices.
        indices=[i for i,x in enumerate(self.log) if x[0]==F]
        if not indices:return 'unissued',0
        i=indices[0];depth=0
        while True:
            H,cert,target,project=self.log[i]
            assert P.verify(H,w) and self.accepts(H,cert)
            if target is None:return i,depth
            w=project(w);assert target<i
            i=target;depth+=1

def fixture():
    iss=Issuer();k=3;seeds=[tuple(rng.randrange(2) for _ in range(4)) for _ in range(k)]
    G=[P.encode(tuple(((i,b),) for i,b in enumerate(s))) for s in seeds]
    # Avoid duplicate literals in the toy base roster (standard possible
    # duplicates in the general proof do not affect exact-message safety).
    if len(set(G))<k:return None
    roots=[iss.issue(f) for f in G]
    root_id,c0=roots[0]
    # Adaptive demand chosen using actual prior response bytes.
    t=c0[-1]%k;F,w=fallback(G[t]);N=lesser(F,w)
    def proj(v):
        z=P.unmark(v)[:5]
        assert z[0]==0
        h=P.mark(z[1:]);assert P.verify(G[t],h);return h
    def min_response():
        i,c=iss.issue(N,roots[t][0],proj)
        assert P.verify(F,w)
        return i,c,w
    d,new=iss.demand(('D',F),min_response);assert new
    same,again=iss.demand(('D',F),lambda: (_ for _ in ()).throw(Exception('should memo')))
    assert same==d and not again
    i,c,w=d
    # Next adaptive raw target decorates previous literal by existing-coordinate
    # tautology. No arbitrary equivalent formula substitution: projector identity.
    x=c[0]%P.width(P.parse(N));N2=P.encode(tuple(P.parse(N))+(((x,0),(x,1)),))
    assert N2!=N
    # False in actual toy standard truth, test intentionally exposed by ambient w.
    def neg_response():
        h,s=iss.issue(N2,i,lambda v:v)
        return h,s
    (h,s),new=iss.demand(('D',N2),neg_response);assert new
    v=less_lift(F,w,P.mark((0,)+seeds[t]))
    assert P.verify(N2,v)
    base,depth=iss.descend(N2,v,s);assert base==roots[t][0] and depth==2
    assert iss.descend(N,v,c)==(roots[t][0],1)
    # Genuine message outside the actual issuance log is classified immediate
    # unissued signature conflict, not added to the log by audit.
    Fresh=P.encode(tuple(P.parse(N2))+(((0,0),(0,1)),))
    assert all(Fresh!=r[0] for r in iss.log)
    s2=iss.sign(Fresh)
    assert iss.descend(Fresh,v,s2)==('unissued',0)
    return len(iss.log)

total=issues=0
for _ in range(180):
    n=fixture()
    if n is not None:total+=1;issues+=n
print(f'{total} actual adaptive signed fixtures, {issues} issued exact literal records, {total} exact memo hits, {2*total} genuine decreasing unsafe transport paths, {total} unissued signature classifications')
print('Toy preimages intentionally ambient-known; no standard OWF or global model safety inferred from these tests.')
