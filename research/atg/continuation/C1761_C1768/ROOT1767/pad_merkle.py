import hashlib, random, importlib.util, sys
from pathlib import Path
sys.setrecursionlimit(10000)
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("proofkeys1767",p)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
def H(x): return hashlib.sha256(x).digest()
def leaf(x): return H(b"L"+bytes([x]))
def node(l,r): return H(b"N"+l+r)
T=A.unmark(A.encode((((0,1),(0,0)),)))
assert len(T)==24
def material(f,m): return tuple(f[:-1])+tuple(T)*m+(1,)
def direct(bits):
    L=len(bits); s=1<<(L-1).bit_length()
    hs=[leaf(b) for b in list(bits)+[0]*(s-L)]
    while len(hs)>1: hs=[node(hs[i],hs[i+1]) for i in range(0,len(hs),2)]
    return hs[0]
def virtual(f,m):
    prefix=f[:-1]; a=len(prefix); end=a+len(T)*m; L=end+1
    h=(L-1).bit_length(); t=len(T)
    phase=[[leaf(x) for x in T]]
    zero=[leaf(0)]
    for k in range(h):
        sh=(1<<k)%t
        phase.append([node(phase[-1][i],phase[-1][(i+sh)%t]) for i in range(t)])
        zero.append(node(zero[-1],zero[-1]))
    def rec(i,k):
        n=1<<k; j=i+n
        if i>=a and j<=end: return phase[k][(i-a)%t]
        if i>=L: return zero[k]
        if k==0:
            if i<a:return leaf(prefix[i])
            if i==end:return leaf(1)
            raise AssertionError("bad leaf")
        return node(rec(i,k-1),rec(i+(1<<(k-1)),k-1))
    return L,rec(0,h)
def message(L,r):
    d=L.to_bytes((L.bit_length()+7)//8 or 1,"big")
    return b"PAD1767"+len(d).to_bytes(4,"big")+d+r
rng=random.Random(1767); count=wits=0
for f in (A.encode(()),A.encode(((),)),A.encode((((0,1),),)),
          A.encode((((2,1),(0,0)),)), A.encode((((0,1),),((0,0),)))):
    for m in (0,1,2,3,4,7,8,9,15,16,32,81):
        G=material(f,m); L,d=virtual(f,m)
        assert L==len(G) and d==direct(G)
        assert A.parse(G)==A.parse(f)+((((0,1),(0,0)),)*m)
        w0=A.width(A.parse(f)); w1=A.width(A.parse(G))
        for a in __import__('itertools').product((0,1),repeat=w0):
            b=a+(0,)*(w1-w0)
            assert A.verify(f,A.mark(a))==A.verify(G,A.mark(b))
            wits+=1
        sk=Ed25519PrivateKey.generate()
        sig=sk.sign(message(len(G),direct(G)))
        sk.public_key().verify(sig,message(L,d))
        badL, badD=virtual(f,m+1)
        try:sk.public_key().verify(sig,message(badL,badD));raise AssertionError("modified length accepted")
        except __import__('cryptography.exceptions',fromlist=['InvalidSignature']).InvalidSignature:pass
        count+=1
for _ in range(50):
    C=tuple(tuple((rng.randrange(5), rng.randrange(2)) for i in range(rng.randrange(1,5))) for _ in range(rng.randrange(1,9)))
    f=A.encode(C);m=rng.randrange(40)
    L,d=virtual(f,m);G=material(f,m)
    assert L==len(G) and d==direct(G)
    count+=1
huge=[]
F=A.encode((((0,1),),))
for k in (40,64,128,256,512,1024):
    m=(1<<k)+3;L,d=virtual(F,m)
    assert L==len(F)+24*m and len(d)==32
    huge.append((k,L.bit_length()))
print(dict(materialized_merkle_equalities=count,actual_witness_lifts=wits,huge_virtual_only=huge))
