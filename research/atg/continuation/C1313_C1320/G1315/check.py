"""Finite controls of old clock fold types; not native execution or proof extraction."""
from math import lcm
from random import Random
rng=Random(1315)

def bounds(b,d):return [b**i for i in range(d+1)]
def types(B,s,p):
    exceptional={t for t in range(1,s) if t<=B[-1]}
    exceptional.update(t for x in B for t in range(x,x+s) if 1<=t<=B[-1])
    return [("e",t) for t in sorted(exceptional)]+[("r",k,r) for k in range(len(B)) for r in range(p)]
def typ_for(B,s,p,t):
    if t<s or any(x<=t<x+s for x in B):return ('e',t)
    return ('r',next(i for i,x in enumerate(B) if x>=t),t%p)
def runs(B,s,p,T,i):
    if T[0]=='e':
        t=T[1];v=min(t,B[i]);return v,t-v
    _,k,r=T
    reduce=lambda rr:s+(rr-s)%p
    return (B[i],reduce(r-B[i])) if i<k else (reduce(r),0)
def runmap(f,a,x):
    while a:
        if a&1:x=f[x]
        f=[f[t] for t in f];a//=2
    return x

state_checks=0;types_checks=0
for _ in range(180):
    S=rng.randrange(2,7);s=S;p=lcm(*range(1,S+1));b=rng.randrange(2,6);d=rng.randrange(1,6);B=bounds(b,d)
    maps=[([rng.randrange(S) for _ in range(S)],[rng.randrange(S) for _ in range(S)]) for j in range(3*(d+1))]
    for t in range(1,B[-1]+1) if B[-1]<70 else [1,B[-1]]+[rng.randrange(1,B[-1]+1) for _ in range(30)]:
        T=typ_for(B,s,p,t); assert T in types(B,s,p);types_checks+=1
        astate=b%S;bstate=astate
        for i,exact in enumerate((min(t,x),t-min(t,x)) for x in B):
            # Each source row map chosen adaptively from previous folded state.
            f,g=maps[(3*i+astate%3)];f2,g2=maps[(3*i+bstate%3)]
            astate=runmap(f,exact[1],g[runmap(f,exact[0],astate)])
            aa,cc=runs(B,s,p,T,i)
            bstate=runmap(f2,cc,g2[runmap(f2,aa,bstate)])
            assert astate==bstate
            state_checks+=1

def advance(u,ell):return (u[0],)+tuple((u[j]+u[j-1])%ell for j in range(1,len(u)))
def fold_step(state,one,ell):
    u,a=state
    return advance(u,ell), tuple((x+(y if one else 0))%ell for x,y in zip(a,u))
def integrate(state,lead,tail,ell):
    for _ in range(lead):state=fold_step(state,False,ell)
    state=fold_step(state,True,ell)
    for _ in range(tail):state=fold_step(state,False,ell)
    return state
poly_checks=0
for _ in range(160):
    ell=rng.choice((2,3,5));h=rng.randrange(1,12);r=h+1;p=1
    while p<r:p*=ell
    s=1;b=rng.randrange(2,5);d=rng.randrange(1,5);B=bounds(b,d);t=rng.randrange(1,B[-1]+1)
    T=typ_for(B,s,p,t);a=((1,)+(0,)*h,(0,)*(h+1));c=a
    for i,x in enumerate(B):
        v=min(t,x)
        a=integrate(a,v,t-v,ell)
        lead,tail=runs(B,s,p,T,i)
        c=integrate(c,lead,tail,ell)
        assert a==c;poly_checks+=1
print(f'type membership checks={types_checks}; adaptive row fold checks={state_checks}; unipotent polynomial moment row checks={poly_checks}')
