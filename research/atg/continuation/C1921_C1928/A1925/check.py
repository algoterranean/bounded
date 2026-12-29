from pathlib import Path
import importlib.util,sys,itertools,random
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1925);parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def bits(i,k):return tuple((i>>(k-1-j))&1 for j in range(k))
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def lift(x):
    b=bits(x,4);return b+(sum(b)%2,)
def preimage(perm,y):
    C=[tuple((i,1-b) for i,b in enumerate(bits(x,4))) for x in range(16) if perm[x]!=y]
    for row in A(5):
        if row[-1]!=sum(row[:-1])%2:C.append(tuple((i,1-b) for i,b in enumerate(row)))
    return make(C)
def less(F,w):
    n=len(w);C=list(parse(F));C.append(tuple((n+i,1) for i in range(n)))
    for i,b in enumerate(w):
        if b==0:C.append(((n+i,0),));continue
        C.append(((n+i,0),(i,0)))
        C.extend(((n+i,0),(j,w[j])) for j in range(i))
    return make(C)
def pack(*xs):return b''.join(len(x).to_bytes(4,'big')+x for x in xs)
class Signer:
    def __init__(self):
        self.c=Ed25519PrivateKey.generate();self.q=Ed25519PrivateKey.generate()
    def issue(self,F,nonce):
        r=nonce;s=self.c.sign(pack(bytes(F),r));t=self.q.sign(pack(b'K fixture',bytes(F),r,s))
        self.verify(F,(r,s,t));return (r,s,t)
    def verify(self,F,record):
        r,s,t=record;self.c.public_key().verify(s,pack(bytes(F),r));self.q.public_key().verify(t,pack(b'K fixture',bytes(F),r,s))
def tape(seed):
    r=random.Random(seed)
    return r.getrandbits(128).to_bytes(16,'big')
def policy(visible,signer,seed):
    # Only publicly exposed table and exact formula, no old extra secret field.
    perm,y,F,old=visible
    r=random.Random(seed)
    # real adaptive transcript uses earlier actual signature bytes
    decision=(r.randrange(3)+old[0][1][0])%3
    if decision==0:
        t=signer.issue(F,tape(seed+1));return ('NEG',F,t)
    if decision==1:
        # toy inverter has public permutation table; real OWF excludes this
        x=perm.index(y);w=lift(x);H=less(F,w)
        t=signer.issue(H,tape(seed+2));return ('MIN',F,w,H,t)
    return ('abort',F)

fixtures=oldchecks=unique=compchecks=conflicts=coupled=pos=neg=abort=signs=0
for s in range(55):
    perm=list(range(16));rng.shuffle(perm)
    seeds=rng.sample(range(16),5);xstar=seeds[4];ystar=perm[xstar]
    oldG=[preimage(perm,perm[x]) for x in seeds[:4]];F=preimage(perm,ystar);w=lift(xstar)
    oldprotected=seeds[:2];allowed=seeds[2:4]
    H0_generators=tuple(allowed);H1_generators=tuple(allowed)+(xstar,)
    # Diagnostic generator-level nonexposure only, not closed-term hardness.
    assert not any(val(F,lift(x)) for x in H0_generators)
    assert any(val(F,lift(x)) for x in H1_generators)
    for G in oldG[:2]:
        for x in H1_generators:assert not val(G,lift(x));oldchecks+=1
    actual=[z for z in A(5) if val(F,z)]
    assert actual==[w];unique+=1
    H=less(F,w);assert not any(val(H,z) for z in A(10));compchecks+=1024
    signer=Signer();old=[signer.issue(G,tape(s*10+i)) for i,G in enumerate(oldG[:2])]
    tn=signer.issue(F,tape(s*10+3));tm=signer.issue(H,tape(s*10+4));signs+=4
    # Separate actual branches, coupled root key, then explicit conflict.
    signer.verify(F,tn);signer.verify(H,tm)
    assert val(F,w);conflicts+=1;fixtures+=1
    visible=(perm,ystar,F,old)
    # Public algorithm sees literally same tuple and same oracle/random tape in both.
    for ss in range(8):
        a=policy(visible,signer,s*100+ss);b=policy(visible,signer,s*100+ss)
        assert a==b;coupled+=1
        if a[0]=='NEG':
            signer.verify(F,a[2]);assert val(F,w);neg+=1
        elif a[0]=='MIN':
            assert val(F,a[2]);assert perm[int(''.join(map(str,a[2][:4])),2)]==ystar
            assert a[3]==less(F,a[2]);signer.verify(a[3],a[4]);pos+=1
        else:abort+=1
print(f'{fixtures} paired raw exposure fixtures, {oldchecks} old target noncollision controls, {unique} unique full witnesses, {compchecks} strict comparator assignment checks')
print(f'{signs} base genuine child/master signed records, {conflicts} explicit nonamalgamation conflicts')
print(f'{coupled} coupled public transcripts: {neg} exposed NEG conflicts, {pos} positive witness projections, {abort} aborts')
print('Toy generator supports and permutation inverse do not establish true cryptographic omission or standard global signature safety.')
