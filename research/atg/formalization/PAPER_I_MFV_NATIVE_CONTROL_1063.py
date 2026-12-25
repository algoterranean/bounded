"""Finite independent control for the literal 17-state MFV code.
Not a proof of the actual unbounded execution theorem."""
from itertools import product
from random import Random

def action(s,a,w,b):
    no=(18,1,w,1,b,1)
    if s==0:return (1,2,w,2,b,2)
    if s==1:
        if a==2:return (1,2,w,1,1,2)
        if a==1:return (2,2,w,1,b,0)
        return no
    if s==2:return (3,0,w,1,b,1) if a==3 else (2,2,w,1,b,1)
    if s==3:
        if b==0:return (4,1,w,1,b,2)
        if a in (1,2):return (3,0,a,2,b,0)
        return no
    if s==4:return (5,1,w,1,b,2)
    if s==5:
        if b==0:return (16,1,w,0,b,1)
        if a in (1,2):return (5+a,1,w,0,b,1)
        return no
    if s in (6,7):return (s+2,1,w,2,b,1) if w==0 else (s,1,w,0,b,1)
    if s in (8,9):return (10+2*(s-8)+(w-1),1,0,2,b,1) if w in (1,2) else no
    if 10<=s<14:
        if w not in (1,2):return no
        ans=(s%2==1 or w==2) if s<12 else (s%2==1 and w==2)
        return (15 if ans else 14,1,0,2,b,1)
    if s in (14,15):return (5,0,s-13,2,b,2) if w==0 else (s,1,w,2,b,1)
    if s==16:return (17 if w==2 else 18,1,w,1,b,1)
    return no

def run(raw):
    X,Y={},{};s=h=k=l=0
    for n in range((len(raw)+2)**2+1):
        if s>=17:return s==17,n
        a=0 if h==0 else 3 if h==len(raw)+1 else 1+raw[h-1]
        s,i,w,j,b,p=action(s,a,X.get(k,0),Y.get(l,0))
        X[k]=w;Y[l]=b
        h=min(len(raw)+1,max(0,h+i-1));k=max(0,k+j-1);l=max(0,l+p-1)
    raise AssertionError("nonterminal within quadratic test clock")

def value(G,I):
    a=len(I);V=[False]*(2*a);V[a:]=I
    for j in range(a-1,0,-1):
        V[j]=(V[2*j] and V[2*j+1]) if G[j] else (V[2*j] or V[2*j+1])
    return V[1]

n=0;worst=0
for a in range(1,7):
    for z in product((0,1),repeat=2*a):
        G,I=z[:a],z[a:];ans,cost=run((1,)*a+(0,)+G+I)
        assert ans==value(G,I),(a,G,I,ans)
        n+=1;worst=max(worst,cost)
r=Random(1063)
for a in [8,16,32,64,100]:
    for _ in range(25):
        G=tuple(r.randrange(2) for _ in range(a));I=tuple(r.randrange(2) for _ in range(a))
        ans,cost=run((1,)*a+(0,)+G+I)
        assert ans==value(G,I)
        n+=1;worst=max(worst,cost)
print(f"PASS {n} valid inputs, worst elapsed {worst}; all within tested inclusive quadratic clock")
