#!/usr/bin/env python3
"""Exact actual-CNF residual frontier, F2 affine basis, exhaustive finite control."""
from pathlib import Path
from itertools import product
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
rng=random.Random(859)

def basis(rows):
    piv={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j in piv:x^=piv[j]
            else:piv[j]=x;break
    return list(piv.values())
def same_span(a,b):
    return len(basis(a+b))==len(a)==len(b)
def project(w,boundary):
    return (w&1)|sum(((w>>j)&1)<<(i+1) for i,j in enumerate(boundary))
def minimal(d):
    return {x:a for x,a in d.items() if not any(y!=x and y&x==y for y in d)}
def tree(names):
    names=list(names)
    if len(names)==1:return names[0]
    rng.shuffle(names);p=rng.randrange(1,len(names))
    return tree(names[:p]),tree(names[p:])
def solve(F,T,exhaust=True):
    cs,mx=parse(F)
    # Remove only tautological clauses; retain all actual names in tree.
    cs=[set(c) for c in cs if not any(-i in c for i in c)]
    masks=[{abs(v) for v in c} for c in cs]
    allmask=(1<<len(cs))-1;checks=0;maxW=0;maxrank=0
    def actual(S,assn):
        return sum((not any(abs(v) in S and assn[abs(v)]==(v>0) for v in C))<<i
                   for i,C in enumerate(cs))
    def recurse(t):
        nonlocal checks,maxW,maxrank
        if isinstance(t,int):
            S={t};raws=[(actual(S,{t:b}),{t:b}) for b in (0,1)]
            B=basis([1|(w<<1) for w,_ in raws])
        else:
            U,a,BU=recurse(t[0]);Vv,b,BV=recurse(t[1]);S=U|Vv
            assert not U&Vv
            raws=[(u&v,aa|bb) for u,aa in a.items() for v,bb in b.items()]
            B=basis([x&y for x in BU for y in BV])
        internal=sum(1<<i for i,C in enumerate(masks) if C<=S)
        boundary=[i+1 for i,C in enumerate(masks) if C&S and C-S]
        Ftr=minimal({w:a for w,a in raws if not(w&internal)})
        rank=len(basis([project(w,boundary) for w in B]))-1
        assert rank>=0 and len(Ftr)<=2**rank
        if exhaust:
            order=sorted(S);ground=[]
            for vals in product((0,1),repeat=len(order)):
                a=dict(zip(order,vals));ground.append((actual(S,a),a))
            G=basis([1|(w<<1) for w,_ in ground])
            assert same_span(B,G)
            tgt=minimal({w:a for w,a in ground if not(w&internal)})
            assert set(Ftr)==set(tgt)
            for w,a in Ftr.items():assert actual(S,a)==w
        maxW=max(maxW,len(Ftr));maxrank=max(maxrank,rank);checks+=1
        return S,Ftr,B
    S,fr,_=recurse(T)
    if fr:
        assert set(fr)=={0}
        word=''.join(str(fr[0].get(i,0)) for i in range(1,mx+1))
        assert V(F,word)
    else:word=None
    return word,checks,maxW,maxrank

total=nodes=0
for _ in range(140):
    r=rng.randrange(1,8)
    cs=[[i] if rng.randrange(2)==0 else [-i] for i in range(1,r+1)]
    cs.extend([[rng.choice((-1,1))*rng.randrange(1,r+1) for _ in range(rng.randrange(1,5))]
               for _ in range(rng.randrange(0,10))])
    if rng.randrange(3)==0:cs=cs[rng.randrange(r):]+[[i,-i] for i in range(1,r+1)]
    F=cnf(cs);ans,c,w,d=solve(F,tree(range(1,r+1)))
    brute=any(V(F,''.join(map(str,a))) for a in product((0,1),repeat=r))
    assert (ans is not None)==brute;total+=1;nodes+=c
F=cnf([list(range(1,13))+[j] for j in range(13,25)])
ans,c,w,d=solve(F,tree(range(1,25)),False)
assert V(F,ans) and w==1
print('E859',total,'actual CNFs',nodes,'exhaustively checked node spans/frontiers; monotone K12,12 incidence width family frontier',w,'actual max affine rank',d,'PASS')
