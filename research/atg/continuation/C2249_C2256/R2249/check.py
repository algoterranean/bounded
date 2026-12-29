from pathlib import Path
from itertools import product
import random, math
C=Path(__file__).resolve().parents[2]
prev=C/'C2241_C2248/R2241/check.py'
env={'__file__':str(prev)}
exec(prev.read_text().split('stats=dict')[0],env)
Q,N,Circuit,bits,yes,packet,rank=(env[k] for k in ('Q','N','Circuit','bits','yes','packet','rank'))

def zero(m):return (0,)*m
def add(x,y,p):return tuple((a+b)%p for a,b in zip(x,y))
def neg(x,p):return tuple(-a%p for a in x)
def span(vs,p,m):
    S={zero(m)}
    for v in vs:S={add(x,tuple(a*b%p for b in v),p) for x in S for a in range(p)}
    return S
def dim(S,p):
    q=len(S);d=0
    while q>1:
        assert q%p==0;q//=p;d+=1
    return d
def tree_leaves(t):
    if isinstance(t,int):return [t]
    return tree_leaves(t[0])+tree_leaves(t[1])
def powernet(tree,spaces,lists,p,s,d,m):
    mod=p**s;allidx=set(tree_leaves(tree));bounds=[]
    def go(t):
        ids=set(tree_leaves(t))
        U=span([v for i in ids for v in spaces[i]],p,m)
        V=span([v for i in allidx-ids for v in spaces[i]],p,m)
        H=U&V
        states=list(product(H,repeat=d));bounds.append(len(states))
        if isinstance(t,int):
            vs=lists[t];S=span(vs,p,m)
            fiber=p**(len(vs)-dim(S,p))
            return {a: pow(fiber,d,mod) for a in states if all(x in S for x in a)}
        L=go(t[0]);R=go(t[1]);out={}
        for a,b in product(L,R):
            c=tuple(add(x,y,p) for x,y in zip(a,b))
            if all(x in H for x in c):out[c]=(out.get(c,0)+L[a]*R[b])%mod
        return out
    v=go(tree).get((zero(m),)*d,0)
    return v,max(bounds)
def coeffs(p,s):
    k=0
    while k*(k+1)//2<s:k+=1
    mod=p**s;c=[1];den=1
    for a in range(1,k+1):
        q=p**a;out=[0]*(len(c)+1)
        for d,v in enumerate(c):out[d]=(out[d]-q*v)%mod;out[d+1]=(out[d+1]+v)%mod
        c=out;den=den*(1-q)%mod
    return [v*pow(den,-1,mod)%mod for v in c]
def poly(c,x,mod):return sum(a*pow(x,i,mod) for i,a in enumerate(c))%mod
rng=random.Random(2249);checks=0
for p in (2,3,5):
    for s in range(1,16):
        c=coeffs(p,s)
        for h in range(30):
            assert poly(c,p**h,p**s)==int(h==0);checks+=1
print('prime-power scalar filters',checks)
# Small actual tensor networks; all spaces and vector lists in same field.
nettests=0
for p in (2,3):
    for t in (((0,1),(2,3)),(0,(1,(2,3)))):
        for z in range(24):
            m=2
            spaces=[[tuple(rng.randrange(p) for _ in range(m))] for i in range(4)]
            lists=[[tuple(a*x%p for x in spaces[i][0]) for a in [rng.randrange(p)]]
                   for i in range(4)]
            K=p**(sum(map(len,lists))-dim(span(sum(lists,[]),p,m),p))
            for s in (1,2,3):
                c=coeffs(p,s);res=0
                for d,a in enumerate(c):
                    val,b=powernet(t,spaces,lists,p,s,d,m)
                    assert val==pow(K,d,p**s)
                    res=(res+a*val)%p**s;nettests+=1
                assert res==int(K==1)
print('explicit tree tuple contractions',nettests)
# Three individually independent and pairwise-disjoint spans with a
# collective dependency. Cut overlap detects dependency, pairwise does not.
V=[[(1,0)],[(0,1)],[(1,1)]]
assert all(len(span(V[i],2,2)&span(V[j],2,2))==1 for i in range(3) for j in range(i))
assert powernet(((0,1),2),V,V,2,1,1,2)[0]==0
print('collective dependency with pairwise-disjoint leaf spans',True)
# Historical literal raw rank-flag compiler (prior fixed tested implementation).
block=prev.read_text().split('# Actual historical fixed raw rank flag')[1].split('H=spaces(2,2)')[0]
exec(block[block.index('m=4;'):],env)
c,good,raw=(env[k] for k in ('c','good','raw'))
# Each party one optional vector; fixed public U_i, row owns first two,
# column syndrome fixes primary input bits of last two (aux omitted).
Sp=[[(1,0,0,0),(0,1,0,0)],[(0,0,1,0)],[(0,1,0,0),(0,0,0,1)],[(1,0,0,0),(0,0,1,0)]]
E,parsed=yes();rawchecks=0;qpack=0;projchecks=0
for z in range(16):
    L=[]
    for i in range(4):
        S=list(sorted(span(Sp[i],2,4)))
        L.append([rng.choice(S)] if rng.randrange(3) else [])
    prim=[]
    for vs in L:
        v=vs[0] if vs else (0,)*4
        prim.extend((int(bool(vs)),*v))
    K=2**(sum(map(len,L))-dim(span(sum(L,[]),2,4),2))
    a=c.assignment(tuple(prim));ok=K==1
    assert bool(a[good])==ok and N.raw_verify(raw,a)==ok
    for s in (1,2,3):
        cc=coeffs(2,s)
        b=sum(v*powernet(((0,1),(2,3)),Sp,L,2,s,d,4)[0] for d,v in enumerate(cc))%2**s
        assert b==int(ok);projchecks+=1
    rawchecks+=1
    if ok and not qpack:
        packet(E,parsed,raw,a);qpack+=1
assert qpack
print('historical actual raw rank flag',rawchecks,'prime-power chart',projchecks,'gates',len(c.g),'raw bits',len(raw),'old Q',qpack)
# Different actual raw rows by fixing first two party primary registers.
# Exposed column gives remaining two primary registers (linear projection);
# the auxiliary witness is repaired by actual fixed gate evaluation.
# This is a direct polynomial decoder on this explicit circuit family,
# not a claim its arbitrary raw chronological frontier is logarithmic.
projected=0;projected_yes=0
for z in range(8):
    L=[]
    for i in range(4):
        S=list(sorted(span(Sp[i],2,4)))
        L.append([rng.choice(S)] if rng.randrange(3) else [])
    prim=[]
    for vs in L:prim.extend((int(bool(vs)),*(vs[0] if vs else (0,)*4)))
    fixed=tuple(prim[:10]);syndrome=tuple(prim[10:20])
    extra=[((i,v),) for i,v in enumerate(fixed)]
    c.C.extend(extra)
    F=c.raw()
    repaired=c.assignment(fixed+syndrome)
    K=2**(sum(map(len,L))-dim(span(sum(L,[]),2,4),2))
    expected=K==1
    assert tuple(repaired[10:20])==syndrome
    assert N.raw_verify(F,repaired)==expected
    projected+=1
    if expected and not projected_yes:
        packet(E,parsed,F,repaired);projected_yes+=1
    del c.C[-len(extra):]
assert projected_yes
print('actual row-fixed projected repair',projected,'full Q',projected_yes)
