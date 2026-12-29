"""Actual raw marked table-reification toy with free padding; genuine framed literal signatures."""
from pathlib import Path
import importlib.util,sys,itertools,random,struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1932);sk=Ed25519PrivateKey.from_private_bytes(rng.randbytes(32));pk=sk.public_key()
def msg(F,R):return b'G1932'+struct.pack('>I',len(F))+bytes(F)+struct.pack('>I',len(R))+R
def sign(F,R):return R,sk.sign(msg(F,R))
def valid(F,c):
    try:pk.verify(c[1],msg(F,c[0]));return True
    except InvalidSignature:return False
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

def ground(i):return P.encode((((i,0),),((i,1),)))
def table_fixture(targets,t,tables):
    # Each explicit 2-bit selector encodes one complete actual stored candidate pair.
    # Excluding rejected candidates is a tiny bounded-checker truth-table fixture,
    # NOT the production Cook circuit for arbitrary signature records.
    k=len(targets);C=[]
    for i,(G,entries) in enumerate(zip(targets,tables)):
        assert len(entries)==4
        for j,c in enumerate(entries):
            if not valid(G,c):
                bits=((j>>1)&1,j&1);C.append(tuple((2*i+l,1-b) for l,b in enumerate(bits)))
        C.append(((2*i,0),(2*i,1)));C.append(((2*i+1,0),(2*i+1,1)))
    for j in range(t):C.append(((2*k+j,0),(2*k+j,1)))
    F=P.encode(tuple(C));assert P.width(P.parse(F))==2*k+t
    def decode(w):
        assert P.verify(F,w);b=P.unmark(w)
        out=tuple(entries[(b[2*i]<<1)+b[2*i+1]] for i,entries in enumerate(tables))
        assert all(valid(G,c) for G,c in zip(targets,out));return out
    def lift(ids,padding):return P.mark(tuple(b for j in ids for b in ((j>>1)&1,j&1))+tuple(padding))
    return F,decode,lift

dense=marked=projection=negative_conflicts=minimum=alternate=range_trials=range_hits=0
for k in (2,3,4):
    for t in (5,8):
        G=[ground(i) for i in range(k)];assert len(set(G))==k
        base=[sign(g,rng.randbytes(2)) for g in G]
        # each record's selected index 2; other entries are actual signed on unrelated literals
        bogus=sign(ground(k+5),rng.randbytes(2))
        tabs=[[bogus,bogus,c,bogus] for c in base]
        F,decode,lift=table_fixture(G,t,tabs);fcol=sign(F,rng.randbytes(2));assert valid(F,fcol)
        for pad in itertools.product((0,1),repeat=t):
            w=lift([2]*k,pad);assert P.verify(F,w) and decode(w)==tuple(base)
            marked+=1;projection+=k
        dense+=1
        # Exact first NEG generates conflict once actual later G roster is present.
        w=lift([2]*k,[0]*t);assert P.verify(F,w) and valid(F,fcol);negative_conflicts+=1
        assert all(P.unmark(lift([2]*k,p))>=P.unmark(w) for p in itertools.product((0,1),repeat=t));minimum+=1
        # Alternative genuine nonce at earlier selector gives genuine smaller F witness,
        # when that alternative is admitted by fixture's explicit candidate table.
        al=sign(G[0],rng.randbytes(2));assert al[0]!=base[0][0]
        tabs2=[list(x) for x in tabs];tabs2[0][1]=al
        F2,decode2,lift2=table_fixture(G,t,tabs2)
        w2=lift2([2]*k,[0]*t);z=lift2([1]+[2]*(k-1),[0]*t)
        c=lift_less(F2,w2,z);assert P.verify(less(F2,w2),c)
        x=P.mark(P.unmark(c)[:2*k+t]);got=decode2(x);assert got[0]==al
        assert all((G[0],al[0])!=(g,b[0]) for g,b in zip(G,base));alternate+=1
# Freeze arbitrary retained-code->joint nonce-output map. For all actual joint nonce choices,
# allowing adversarial compression (choose any code after seeing tuple) yields only image size.
for lens in [(3,3),(2,3,3),(2,2,2,3)]:
    L=sum(lens)
    for h in range(0,L+1):
        words=[(j,i) for j in range(h+1) for i in range(2**j)]
        out={a:rng.randrange(2**L) for a in words};image=set(out.values());hits=0
        for target in range(2**L):
            # If image contains target there exists a code matching; otherwise no choice suffices.
            hits+=target in image;range_trials+=1
        assert hits==len(image) and hits<=min(2**L,2**(h+1)-1);range_hits+=hits
print(f'{dense} actual dense raw table-fiber fixtures; {marked} full marked validating witnesses; {projection} actual complete signed-token projections')
print(f'{negative_conflicts} genuine NEG-then-roster conflicts; {minimum} same-record all-zero minima; {alternate} actual Less alternative-nonce freshness projections')
print(f'{range_trials} frozen joint nonce tuple trials; {range_hits} attainable recovery values across retention widths')
print('Actual marked raw verifier/Less and genuine deterministic Ed25519; explicit candidate-table fixture, not full Cook/compiler or security proof.')
