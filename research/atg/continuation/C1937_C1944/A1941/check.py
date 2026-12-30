from pathlib import Path
import importlib.util,sys,itertools,random,os
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1941);parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def pad(F,W):
    C=list(parse(F))
    # Fixed actual tautological clause, no new variable for these fixtures.
    step=1
    while len(make(C))<W:
        C.extend([((0,0),(0,1))]*step);step*=2
    return make(C)
def pack(*xs):return b''.join(len(x).to_bytes(4,'big')+x for x in xs)
class Ledger:
    def __init__(self):
        self.c=Ed25519PrivateKey.generate();self.q=Ed25519PrivateKey.generate();self.log={}
    def issue(self,F,width,guard):
        if width<guard:raise ValueError('old virtual width guard')
        r=os.urandom(width);s=self.c.sign(pack(bytes(F),r));t=self.q.sign(pack(b'K fixture',bytes(F),r,s))
        self.log[(F,r)]=(s,t);self.verify(F,(r,s,t));return (r,s,t)
    def verify(self,F,t):
        r,s,m=t;self.c.public_key().verify(s,pack(bytes(F),r));self.q.public_key().verify(m,pack(b'K fixture',bytes(F),r,s))
def rawbits(x):return tuple((b>>j)&1 for b in x for j in range(8))
def bytesbits(w):
    assert len(w)%8==0
    return bytes(sum(w[i+j]<<j for j in range(8)) for i in range(0,len(w),8))

stages=rows=pres=records=debt=reject=leaks=extent=0
for _ in range(6):
    L=Ledger();n=8;H_old=rng.randrange(25,80);qwidth=32
    R=[]
    for _ in range(rng.randrange(1,5)):
        clauses=[((i,0),(i,1)) for i in range(3)]
        clauses += [tuple((rng.randrange(3),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,4))]
        R.append(make(clauses))
    W=2+n+qwidth+H_old+sum(map(len,R));Rp=[pad(F,W) for F in R]
    # charged illustrative pack bound, includes all raw row words, not merely selected witnesses
    M=sum(map(len,Rp))+16*len(Rp);H=n+1+max(H_old,M)
    assert H>=H_old and H>M+n;stages+=1
    for F,Fp in zip(R,Rp):
        assert len(Fp)>=W
        for w in A(3):assert val(F,w)==val(Fp,w);pres+=1
        t=L.issue(Fp,H,H_old);records+=1
        # proxy byte extent for finite fixture; actual full histories paper-bound
        assert len(Fp)+sum(map(len,t))+qwidth <= len(Fp)**4;extent+=1
        rows+=1
    # old optimizer stage rejects any short token, even for actual contradiction
    F=make((((0,0),),((0,1),)));assert not any(val(F,w) for w in A(1))
    B=4;guard=32
    try:L.issue(F,B,guard)
    except ValueError:reject+=1
    else:raise AssertionError('admitted short call')
    assert not any(g==F and len(r)<=B for g,r in L.log)
    # diagnostic exact short-record slot query (not full Cook compiler):
    # witness slot 1 becomes available only after genuine short call.
    C=make((((0,1),),));Cp=pad(C,guard*2)
    old=L.issue(Cp,guard,guard);L.verify(Cp,old)
    short=L.issue(F,B,0);L.verify(F,short)
    assert len(short[0])<=B and val(Cp,(1,));debt+=1
    # Unrestricted short private virtual token can be encoded in an unrelated
    # unconstrained marked witness, and recovered exactly after log stripping.
    U=make((((0,1),),));v=L.issue(U,3,0)
    payload=b''.join(v);w=rawbits(payload)
    free=make(tuple(((i,0),(i,1)) for i in range(len(w))))
    assert val(free,w)
    recovered=bytesbits(w);r=recovered[:3];sig=recovered[3:67];master=recovered[67:]
    assert (r,sig,master)==v and (U,r) in L.log
    L.verify(U,(r,sig,master));assert val(U,(1,));leaks+=1
print(f'{stages} actual balanced padded stages, {rows} padded rows, {pres} witness equivalence checks, {records} real signed retained-style records, {extent} fixture byte extent bounds')
print(f'{reject} old-width guard rejects, {debt} short-record debt conflicts, {leaks} exact leaked authentic virtual token reconstructions')
print('Diagnostic short-reification slot and byte estimates only, not actual production Cook signature checker/history or full nonstandard optimizer proof.')
