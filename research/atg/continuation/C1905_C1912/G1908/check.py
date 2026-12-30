"""Finite actual raw reification fixtures. A tiny record table replaces
production full bounded-verifier Cook compilation, but uses actual
marked Val, exact Less syntax, genuine signed message pairs and registry."""
from pathlib import Path
from itertools import product
import importlib.util,sys,random,struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1908);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def msg(F,salt):return b'G1908-q'+struct.pack('>I',len(F))+bytes(F)+salt
def sign(F):
    salt=rng.randbytes(16);return salt+sk.sign(msg(F,salt))
def valid(F,c):
    try:pk.verify(c[16:],msg(F,c[:16]));return len(c)==80
    except InvalidSignature:return False
def less(F,w):
    C=list(P.parse(F));b=P.unmark(w);n=len(b);C.append(tuple((n+i,1) for i in range(n)))
    for i in range(n):
        s=n+i
        if not b[i]:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        for j in range(i):C.append(((s,0),(j,b[j])))
    return P.encode(tuple(C))
def recover(F,N):
    C=P.parse(F);D=P.parse(N);n=P.width(C)
    if D is None or tuple(D[:len(C)])!=tuple(C):return None
    j=len(C)
    if j>=len(D) or tuple(D[j])!=tuple((n+i,1) for i in range(n)):return None
    j+=1;b=[]
    for i in range(n):
        s=n+i
        if j>=len(D):return None
        if tuple(D[j])==((s,0),):b.append(0);j+=1
        elif tuple(D[j])==((s,0),(i,0)):
            b.append(1);j+=1
            for k in range(i):
                if j>=len(D) or tuple(D[j])!=((s,0),(k,b[k])):return None
                j+=1
        else:return None
    w=P.mark(tuple(b))
    if j!=len(D) or less(F,w)!=N:return None
    return w

def lift(F,w,z):
    x=P.unmark(z);y=P.unmark(w);i=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    assert x[:i]==y[:i] and x[i]==0 and y[i]==1
    v=P.mark(x+tuple(int(j==i) for j in range(len(x))))
    assert P.verify(less(F,w),v);return v

def target(F,d):return F if d[0]=='N' else less(F,d[1])
def cert(d):return d[-1]
def accepts(F,d):
    return (d[0]=='N' or P.verify(F,d[1])) and valid(target(F,d),cert(d))

def fixture_R(F,entries):
    assert len(entries)==len(set(entries))
    n=max(1,(len(entries)-1).bit_length())
    # Width-preserving tautological marker deliberately different from F.
    marks=[((n-1,0),(n-1,1)),((n-1,1),(n-1,0))]
    # choose prefix not equal to F first clause; encoder preserves order.
    mark=marks[0] if marks[0]!=P.parse(F)[0] else marks[1]
    C=[mark]
    for bits in product((0,1),repeat=n):
        j=sum(b<<(n-1-i) for i,b in enumerate(bits))
        if j>=len(entries) or not accepts(F,entries[j]):
            C.append(tuple((i,1-b) for i,b in enumerate(bits)))
    R=P.encode(tuple(C))
    # Table indices uniquely name actual stored full demand records.
    def wit(j):return P.mark(tuple((j>>(n-1-i))&1 for i in range(n)))
    def proj(v):
        assert P.verify(R,v)
        j=sum(b<<(n-1-i) for i,b in enumerate(P.unmark(v)))
        return entries[j]
    assert R!=F and P.parse(R)[0]!=P.parse(F)[0]
    return R,wit,proj

def classify(F,d,e,log):
    assert accepts(F,d) and accepts(F,e) and d!=e
    if d[0]=='N' and e[0]=='M':
        assert P.verify(F,e[1]) and F in log
        return 'old'
    if d[0]=='M' and e[0]=='N':
        assert P.verify(F,d[1]) and F not in log
        return 'fresh'
    if d[0]=='M' and e[0]=='M':
        w,z=d[1],e[1]
        if P.unmark(z)<P.unmark(w):
            assert P.verify(less(F,w),lift(F,w,z)) and less(F,w) in log
            return 'old'
        if P.unmark(w)<P.unmark(z):
            N=target(F,e)
            assert recover(F,N)==z and P.verify(N,lift(F,z,w)) and N not in log
            return 'fresh'
    assert target(F,d)==target(F,e) and cert(d)!=cert(e)
    assert log[target(F,d)]==cert(d) and cert(e)!=log[target(F,d)]
    return 'suf'

old=fresh=suf=registry=lifted=recur=0
for _ in range(50):
    F=P.encode((((2,0),(2,1)),))
    models=[P.mark(x) for x in product((0,1),repeat=3) if P.verify(F,P.mark(x))]
    w=models[3];d=('M',w,sign(less(F,w)))
    other=[('N',sign(F)),('M',models[1],sign(less(F,models[1]))),('M',models[6],sign(less(F,models[6]))),('M',w,sign(less(F,w)))]
    R,wr,decode=fixture_R(F,other+[d]);v=wr(4);assert P.verify(R,v) and decode(v)==d
    NR=less(R,v);assert NR!=F and all(recover(F,NR)!=u for u in models)
    log={target(F,d):cert(d),NR:sign(NR)}
    for i,e in enumerate(other):
        z=wr(i);assert P.verify(R,z) and P.unmark(z)<P.unmark(v)
        a=lift(R,v,z);assert P.verify(NR,a)
        e2=decode(P.mark(P.unmark(a)[:len(P.unmark(v))]));assert e2==e
        k=classify(F,d,e2,log)
        old+=k=='old';fresh+=k=='fresh';suf+=k=='suf';lifted+=1
    for u in models:
        N=less(F,u);assert recover(F,N)==u
        forbid=P.unmark(u)>P.unmark(w)
        if forbid:
            assert P.verify(N,lift(F,u,w))
            assert N not in log;registry+=1
    # Recursive debt: accepted MIN on R, alternate R MIN at earlier word.
    dR=('M',v,log[NR]);z=wr(0);dRalt=('M',z,sign(less(R,z)))
    R2,w2,dec2=fixture_R(R,[dRalt,dR]);root=w2(1);NR2=less(R2,root)
    log[NR2]=sign(NR2)
    q=lift(R2,root,w2(0));assert P.verify(NR2,q)
    alt=dec2(P.mark(P.unmark(q)[:len(P.unmark(root))]))
    assert classify(R,dR,alt,log)=='old'
    recur+=1
    # old negative vs supplied alternate genuinely positive
    nd=('N',sign(F));md=other[1]
    assert classify(F,nd,md,{F:cert(nd)})=='old';old+=1
print(f'{lifted} actual bounded-record-table Less projections; {old} prior issued contradiction paths, {fresh} forbidden exact/family literal paths, {suf} alternate valid signature-pair classifications')
print(f'{registry} exact comparator-family parser and known witness checks; {recur} recursive two-level reification descent fixtures')
print('Tiny explicit candidate-table reification, genuine salted Ed25519 pair fixtures; no production full checker Cook circuit or SUF security assertion from tests.')
