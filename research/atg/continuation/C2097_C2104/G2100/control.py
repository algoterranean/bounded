"""Independent exact structural streaming schedule and actual G2020 receipts
in both directions. Universal standard proofs in Forward.lean; finite native
execution corroborates but is not a universal physical simulation theorem."""
import sys,random,itertools
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2017_C2024/G2020'))
from proof import S,N,forward,backward,actual_receipt
def idx(l):return 2*(abs(l)-1)+int(l>0)
def msk(xs):
    r=0
    for x in xs:r|=1<<x
    return r
def mask(c):return msk(map(idx,c))
def chain(n,L,s,c):
    if not c:return [[]]
    out=[];p=None
    for j,(v,b) in enumerate(c):
        l=2*(n+s+j)+b;q=2*(n+L+s+j)+1
        out.append([l,q] if p is None else [p^1,l,q]);p=q
    out.append([p^1])
    return out
def structural(C):
    n=S.width(C);ls=[l for c in C for l in c];L=len(ls)
    out=[];s=0
    for j,c in enumerate(C):
        assert s==sum(map(len,C[:j]))
        out+=chain(n,L,s,c);s+=len(c)
        # exact chain cursor decomposition at arbitrary current boundary
        rest=[];off=s
        for d in C[j+1:]:rest+=chain(n,L,off,d);off+=len(d)
        assert off==L
        allc=[];off=0
        for d in C:allc+=chain(n,L,off,d);off+=len(d)
        assert out+rest==allc
    edges=[]
    for i,(v,b) in enumerate(ls):
        group=[j for j,(w,_) in enumerate(ls) if w==v]
        j=next((j for j in group if j>i),group[0])
        edges.append([2*(n+i),2*(n+j)+1])
    return out+edges,ls
def forwardDefs(C,ls):
    n=S.width(C);L=len(ls);defs=[]
    for i,(v,b) in enumerate(ls):
        q=2*(n+i)+1;x=2*v+1
        defs.extend([[q^1,x],[q,x^1]])
    i=0;aux=0
    for c in C:
        p=None
        for _,b in c:
            l=2*(n+i)+b;q=2*(n+L+i)+1
            defs.append([q^1,l^1])
            if p is None:defs.append([q,l])
            else:defs.extend([[q^1,p],[q,p^1,l]])
            p=q;i+=1;aux+=1
    return defs,aux
def backwardDefs(C,ls):
    n=S.width(C);names=[v for v,b in ls];defs=[]
    for v in range(n):
        x=2*v+1
        if v in names:
            q=2*(n+names.index(v))+1
            defs.extend([[x^1,q],[x,q^1]])
        else:defs.append([x^1])
    return defs
P,q,R=S.compile_source(('start',),S.sparse_step)
rng=random.Random(2100)
cases=[(),((),),(((0,1),),),(((2,0),(2,1),(2,0)),),(((4,1),(1,0)),((4,0),))]
for _ in range(37):
    n=rng.randrange(1,5)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,4))))
steps=fwrows=bwrows=fwgoals=bwgoals=aux=fwcheck=bwcheck=0
for C in cases:
    n=S.width(C);target,ls=structural(C);L=len(ls);cap=2*(n+2*L)
    F=N.encode_formula(C);K,t=S.native(P,F);steps+=t
    D=S.rawparse(K);rawtarget=tuple(tuple((x//2-n,x%2) for x in c) for c in target)
    assert D==rawtarget and N.encode_formula(rawtarget)==K
    fd,na=forwardDefs(C,ls);bd=backwardDefs(C,ls);aux+=na
    fbs=[msk(2*v+b for v,b in c) for c in C]+list(map(msk,fd))
    bbs=list(map(msk,target+bd))
    assert all(0<=m<1<<cap for m in fbs+bbs)
    for fn,rev,bs,gs in [(forward,False,fbs,list(map(msk,target))),
                         (backward,True,bbs,[msk(2*v+b for v,b in c) for c in C])]:
        R,refs=fn(C)
        assert actual_receipt(F,K,R,refs,rev)
        assert [mask(c) for c in R.base+R.defs]==bs
        assert [mask(R.lines[j]) for j in refs]==gs
        if rev:bwrows+=len(R.lines);bwgoals+=len(refs)
        else:fwrows+=len(R.lines);fwgoals+=len(refs)
    for a in itertools.product((0,1),repeat=n):
        z=S.forward(C,a)
        assert N.raw_verify(F,a)==N.raw_verify(K,z)
        if N.raw_verify(F,a):fwcheck+=1
    if 2*L<=10:
        for z in itertools.product((0,1),repeat=2*L):
            if N.raw_verify(K,z):
                assert N.raw_verify(F,S.backward(C,z));bwcheck+=1
print('actual physical D2010 cases',len(cases),'steps',steps,'forward receipts',len(cases),'rows',fwrows,'goals',fwgoals,
 'backward receipts',len(cases),'rows',bwrows,'goals',bwgoals,'aux occurrence definitions',aux,
 'forward valid witness transports',fwcheck,'backward valid witness transports',bwcheck)
