from pathlib import Path
import importlib.util,sys,itertools,random,os
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1909); parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def bits(i,k):return tuple((i>>(k-1-j))&1 for j in range(k))
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def less(F,w):
    n=len(w);C=list(parse(F));C.append(tuple((n+i,1) for i in range(n)))
    for i,b in enumerate(w):
        if b==0:C.append(((n+i,0),));continue
        C.append(((n+i,0),(i,0)))
        C.extend(((n+i,0),(j,w[j])) for j in range(i))
    return make(C)
def liftless(z,w):
    i=next(i for i,(a,b) in enumerate(zip(z,w)) if a!=b);assert z<w
    return z+tuple(int(j==i) for j in range(len(w)))
def pack(*xs):return b''.join(len(x).to_bytes(4,'big')+x for x in xs)
class Ledger:
    def __init__(self):
        self.c=Ed25519PrivateKey.generate();self.q=Ed25519PrivateKey.generate()
        self.memo={};self.ord={};self.settled={}
    def token(self,N):
        r=os.urandom(16);s=self.c.sign(pack(bytes(N),r));t=self.q.sign(pack(b'K',bytes(N),r,s));return (r,s,t)
    def verify(self,N,t):
        r,s,m=t;self.c.public_key().verify(s,pack(bytes(N),r));self.q.public_key().verify(m,pack(b'K',bytes(N),r,s))
    def issue(self,N):
        for F,(w,d) in self.settled.items():
            if w is not None:
                if N==F:raise ValueError('embargo F')
                # Tiny diagnostic decoding; production scans comparator shape.
                for u in A(len(w)):
                    if u>w and N==less(F,u):raise ValueError('embargo greater comparator')
        if N not in self.memo:self.memo[N]=self.token(N);self.ord[N]=len(self.ord)
        return self.memo[N]
    def reg(self,F,w,t):
        N=F if w is None else less(F,w)
        if w is not None:assert val(F,w)
        self.verify(N,t);assert self.memo[N]==t;self.settled[F]=(w,t)
    def compare(self,F,dnew):
        w,t=self.settled[F];u,s=dnew;N=F if u is None else less(F,u)
        self.verify(N,s)
        if u is not None:assert val(F,u)
        if w==u:
            if s==t:return ('same',N,None)
            assert self.memo.get(N)!=s;return ('fresh',N,None)
        if w is None:return ('earlier',F,u)
        if u is not None and u<w:return ('earlier',less(F,w),liftless(u,w))
        if self.memo.get(N)!=s:return ('fresh',N,None)
        return ('earlier',N,w if u is None else liftless(w,u))
def diagnostic_R(records,tag):
    C=[]
    for i in range(4):
        if i not in records:C.append(tuple((j,1-b) for j,b in enumerate(bits(i,2))))
    for row in A(3):
        if row[-1]!=sum(row[:-1])%2:C.append(tuple((j,1-b) for j,b in enumerate(row)))
    C += [((0,0),(0,1))]*tag
    return make(C)
def lift(i):
    b=bits(i,2);return b+(sum(b)%2,)
fixtures=levels=earlier=fresh=embargo=debt=liftcontrols=issued=0
for _ in range(24):
    L=Ledger();F=make((((0,1),(0,0)),((1,1),(1,0))))
    w=(0,0);u=(1,0)
    old=L.issue(less(F,u));t=L.issue(less(F,w));L.reg(F,w,t);fixtures+=1
    assert L.issue(less(F,w))==t
    for N in [less(F,u),F]:
        try:L.issue(N)
        except ValueError:embargo+=1
        else:raise AssertionError('future competitor permitted')
    forged=L.token(F)
    R=diagnostic_R({0:(u,old),1:(None,forged),2:(w,t)},1);wr=lift(2)
    assert val(R,wr)
    nr=less(R,wr);tr=L.issue(nr)
    for i,d in [(0,(u,old)),(1,(None,forged))]:
        wp=lift(i);assert wp<wr and val(nr,liftless(wp,wr))
        kind,N,z=L.compare(F,d)
        if kind=='earlier':assert val(N,z) and L.ord[N]<L.ord[nr];earlier+=1
        else:assert kind=='fresh';fresh+=1
    L.reg(R,wr,tr);levels+=1
    for level in range(2,5):
        fnew=L.token(less(R,wr))
        nextR=diagnostic_R({1:(wr,fnew),2:(wr,tr)},level);wn=lift(2);assert val(nextR,wn)
        nxt=less(nextR,wn);tn=L.issue(nxt)
        assert val(nxt,liftless(lift(1),wn))
        kind,N,z=L.compare(R,(wr,fnew));assert kind=='fresh';fresh+=1
        L.reg(nextR,wn,tn);levels+=1;R,wr,tr=nextR,wn,tn
    issued+=len(L.memo)
R=diagnostic_R({2:True},1);rw=lift(2)
for n in range(1,5):
    for _ in range(35):
        C=[((i,0),(i,1)) for i in range(n)]
        C += [tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,3))) for _ in range(rng.randrange(1,6))]
        G=make(C);T=make(parse(R)+tuple(tuple((j+len(rw),b) for j,b in c) for c in parse(G)))
        gs=[z for z in A(n) if val(G,z)]
        assert val(R,rw)
        if gs:
            for z in gs:assert val(T,rw+z);liftcontrols+=1
        else:assert not any(val(T,rw+z) for z in A(n))
        debt+=1
print(f'{fixtures} initial ledgers, {levels} certified reification levels, {earlier} actual earlier-token projections, {fresh} real valid unissued pair classifications, {embargo} embargo rejects, {issued} actual issued signed pairs')
print(f'{debt} checked debt conjunctions, {liftcontrols} exact direct-extension lifts')
print('Diagnostic R explicit tiny deterministic record-slot truth table: chronology/classification only, not production Cook signature checker or cryptographic hardness.')
