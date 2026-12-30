"""Independent structuralTarget and global base/goal link, actual source
execution and G2020 backward receipts. This is finite corroboration of
the universal Lean structural theorem, not native-step formalization."""
import sys,random,itertools
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2017_C2024/G2020'))
from proof import S,N,forward,backward,actual_receipt,transform
def idx(l):return 2*(abs(l)-1)+int(l>0)
def mask_idx(xs):
    r=0
    for i in xs:r|=1<<i
    return r
def mask(c):return mask_idx(map(idx,c))
def targetIndices(C):
    n=S.width(C);L=sum(map(len,C));ls=[l for c in C for l in c]
    i=0;chains=[];first_rules=[]
    for c in C:
        if not c:chains.append([]);continue
        prev=None;seen=set();selected=[]
        for v,b in c:
            cp=2*(n+i)+b;aux=2*(n+L+i)+1
            chains.append([cp,aux] if prev is None else [prev^1,cp,aux])
            old=2*v+b
            if old not in seen:seen.add(old);selected.append((old,cp))
            prev=aux;i+=1
        chains.append([prev^1]);first_rules.append(selected)
        assert {old for old,_ in selected}=={2*v+b for v,b in c}
        assert len(selected)==len(seen)
    for i,(v,b) in enumerate(ls):
        g=[j for j,(w,_) in enumerate(ls) if w==v]
        j=next((j for j in g if j>i),g[0])
        chains.append([2*(n+i),2*(n+j)+1])
    assert all(2*n<=x<2*(n+2*L) for d in chains for x in d)
    return chains,first_rules
def pack(w,xs):
    r=0
    for x in reversed(xs):r=x+(r<<w)
    return r
P,q,R=S.compile_source(('start',),S.sparse_step)
rng=random.Random(2092)
cases=[(),((),),(((0,1),),),(((2,0),(2,1),(2,0)),),(((4,1),(1,0)),((4,0),))]
for _ in range(37):
    n=rng.randrange(1,5)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,4))))
steps=rows=goals=first=phys=0
for C in cases:
    n=S.width(C);L=sum(map(len,C));cap=2*(n+2*L)
    F=N.encode_formula(C);K,t=S.native(P,F);steps+=t
    D=S.rawparse(K);target,rules=targetIndices(C)
    reconstructed=tuple(tuple((p//2-n,p%2) for p in c) for c in target)
    assert reconstructed==D and N.encode_formula(reconstructed)==K
    names=[v for c in C for v,b in c]
    defs=[]
    for v in range(n):
        if v in names:
            c=n+names.index(v)
            defs.extend([[2*v,2*c+1],[2*v+1,2*c]])
        else:defs.append([2*v])
    bs=[mask_idx(c) for c in target+defs]
    assert all(b<1<<cap for b in bs)
    R,refs=backward(C);assert actual_receipt(F,K,R,refs,True)
    assert bs==[mask(c) for c in R.base+R.defs]
    assert [mask(R.lines[j]) for j in refs]==[mask_idx(2*v+b for v,b in c) for c in C]
    for z in itertools.product((0,1),repeat=min(2*L,8)):
        if len(z)!=2*L or not N.raw_verify(K,z):continue
        a=tuple(z[names.index(v)] if v in names else 0 for v in range(n))
        assert N.raw_verify(F,a)
        assert a==S.backward(C,z)
        phys+=1
    Fr,frefs=forward(C);assert actual_receipt(F,K,Fr,frefs,False)
    first+=sum(map(len,rules));rows+=len(R.lines);goals+=len(refs)
print('actual D2010 raw cases',len(cases),'steps',steps,'full backward receipts',len(cases),'exact base/goal rows',rows,'source goals',goals,'raw witness transports',phys,'first-distinct forward rules',first)
