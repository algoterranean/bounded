"""Finite genuine raw fixture: candidate indices name explicit Ed25519
records. This tests actual signature extraction/forced fallback, not a
production CNF compiler for all Ed25519 signatures or a security break."""
from pathlib import Path
from itertools import product
import importlib.util,sys,random,struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1900)
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def msg(F,nonce):return b'G1900-q0'+struct.pack('>I',len(F))+bytes(F)+nonce
def sign(F):
    nonce=rng.randbytes(16)
    return nonce+sk.sign(msg(F,nonce))
def accepts(F,c):
    try:pk.verify(c[16:],msg(F,c[:16]));return len(c)==80
    except InvalidSignature:return False
def encode_table(B,cs):
    # Actual raw two-bit finite table selecting a concrete full signature
    # record. Full production query would Cook the real checker over *all*
    # capped record bytes; this fixture enumerates four supplied candidates.
    C=[]
    for bits in product((0,1),repeat=2):
        i=2*bits[0]+bits[1]
        if not accepts(B,cs[i]):C.append(tuple((j,1-v) for j,v in enumerate(bits)))
    C.append(((1,0),(1,1)))
    return P.encode(tuple(C))
def fallback(G):
    C=P.parse(G);n=P.width(C)
    F=P.encode(tuple(((0,1),)+tuple((i+1,b) for i,b in c) for c in C)+tuple(((0,0),(i+1,0)) for i in range(n)))
    return F,P.mark((1,)+(0,)*n)
def less(F,w):
    C=list(P.parse(F));b=P.unmark(w);n=len(b)
    C.append(tuple((n+i,1) for i in range(n)))
    for i in range(n):
        s=n+i
        if b[i]==0:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        for j in range(i):C.append(((s,0),(j,b[j])))
    return P.encode(tuple(C))
def lift_less(F,w,z):
    x=P.unmark(z);y=P.unmark(w);j=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    assert x[:j]==y[:j] and x[j]==0 and y[j]==1
    v=P.mark(x+tuple(int(k==j) for k in range(len(x))))
    assert P.verify(less(F,w),v)
    return v
def good_demand(F,r):
    if r[0]=='NEG':return accepts(F,r[1]) and 8*len(r[1])<=(256+len(F)+2)**2
    w,c=r[1:];G=less(F,w)
    return P.verify(F,w) and accepts(G,c) and 8*len(c)<=(256+len(G)+2)**2

reg=[];issued=[];forced=ambient=conflicts=projection=forgery=reject=0
for _ in range(60):
    # Use a real previous issued signature byte as adaptive source data.
    # Tiny formula B has known valid witness; its actual exact literal is
    # added to never-sign registry before issuing a new Less certificate.
    seed=issued[-1][1][0]%2 if issued else 0
    B=P.encode((((0,seed),),)+tuple(((0,0),(0,1)) for _ in range(len(reg)+1)))
    vB=P.mark((seed,));assert P.verify(B,vB)
    if B in reg: raise AssertionError('padded protected literals must be distinct')
    if any(B==F for F,_ in issued):raise AssertionError('protected literal must be fresh')
    reg.append(B)
    # The ambient secret key can manufacture real signatures on B. These
    # are intentionally generated *outside* the permitted issuer log to
    # test the extraction/freshness distinction, not an attack simulation.
    true=sign(B);bad=bytearray(true);bad[-1]^=1;bad=bytes(bad)
    cs=[bad,bad,bad,bad];i=rng.randrange(4);cs[i]=true
    V=encode_table(B,cs);F,w=fallback(V)
    assert P.verify(F,w) and B!=F and B!=less(F,w)
    # Always-positive F rejects NEG through known fallback.
    neg=('NEG',sign(F));assert good_demand(F,neg)
    assert P.verify(F,w) and accepts(F,neg[1]);conflicts+=1
    z=P.mark((0, i//2,i%2));assert P.verify(F,z) and P.unmark(z)<P.unmark(w)
    r=('MIN',z,sign(less(F,z)));assert good_demand(F,r)
    v=P.mark(P.unmark(z)[1:]);assert P.verify(V,v)
    c=cs[2*P.unmark(v)[0]+P.unmark(v)[1]]
    assert accepts(B,c) and P.verify(B,vB);ambient+=1;conflicts+=1
    # Legitimate source response uses nonambient fallback and signs Less.
    N=less(F,w)
    if N in reg:raise AssertionError('forbidden sign request')
    tok=sign(N);issued.append((N,tok));assert good_demand(F,('MIN',w,tok));forced+=1
    # Actual ambient smaller witness contradicts signed Less and transports
    # to literal B forgery exactly.
    u=lift_less(F,w,z)
    assert P.verify(N,u)
    zv=P.unmark(u)[:3]
    c=cs[2*zv[1]+zv[2]]
    assert accepts(B,c) and P.verify(B,vB);projection+=1
    assert not any(B==literal for literal,_ in issued);forgery+=1
    assert B in reg;reject+=1
print(f'{forced} feasible literal fallback responses, {ambient} earlier ambient MIN conflict paths, {conflicts} exact conflict projections (NEG or earlier MIN)')
print(f'{projection} raw Less-to-signature-pair extractions, {forgery} fresh literal classifications, {reject} dynamic never-sign registry denials')
print('Finite candidate table, actual Ed25519 signatures with ambient test secret; not production full verifier Cook circuit or real security attack.')
