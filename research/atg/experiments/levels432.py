"""D432 finite controls of crossing-level ranges and actual nonemitting marker barrier."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,V,cnf

marker=cnf([[1,-1]]);pattern='000010';assert marker.startswith(pattern)
partials=['','0','1','00','01','10','11']
states=[(a,b) for a in partials for b in range(len(pattern))]
q0=len(states);q=q0+3
def trans(s,i,a,b):
    if i==3:return q,a,b,1,1,1,0
    if i==0:return (0 if s<q0 else q0),a,b,2,1,1,0
    if s>=q0:
        z=s-q0
        return q0+(z+1)%3,a,b,0 if z==2 else 2,1,1,0
    partial,k=states[s];bit=str(i-1)
    word=pattern[:k]+bit
    if word.endswith(pattern):return q0,a,b,2,1,1,0
    k=max(j for j in range(len(pattern)) if word.endswith(pattern[:j]))
    partial+=bit;x=0
    if len(partial)==3:
        x=1 if partial=='100' else 0;partial=''
    return states.index((partial,k)),a,b,2,1,1,x
e=table(q,trans)
# Check exact marker graph from all possible non-U profiles, and U closure on all scan rows.
for s,a,b in product(range(q0,q),range(3),range(3)):
    for i in range(4):
        d,aa,bb,di,dj,dk,x=trans(s,i,a,b)
        assert x==0 and (d>=q or d>=q0)
for s0,a,b in product(range(q0),range(3),range(3)):
    s=s0
    for v in marker:
        d,aa,bb,di,dj,dk,x=trans(s,int(v)+1,a,b)
        s=d
        if s>=q0:break
        assert di==2
    assert q0<=s<q

def trace(e,F):
    q,rs=read_table(e);raw=[0]+[int(v)+1 for v in F]+[3]
    i=s=a=b=0;ell=0;out='';R=defaultdict(list);cuts=defaultdict(list)
    for _ in range((len(F)+2)**2):
        d,aa,bb,di,dj,dk,x=rs[((s*4+raw[i])*3+a)*3+b]
        assert dj==dk==1
        j=min(len(raw)-1,max(0,i+di-1))
        if x:ell+=1;out+=str(x-1)
        R[ell].append((i,j))
        if i!=j:cuts[min(i,j)].append((ell,d,aa,bb,j-i))
        i,s,a,b=j,d,aa,bb
        if s>=q:break
    return s==q,out,R,cuts
def ranges(F,R,cuts):
    # Every output level's transition interval crosses exactly its min/max range.
    D={ell:(min(min(i,j) for i,j in rr),max(max(i,j) for i,j in rr)) for ell,rr in R.items()}
    active=[]
    for x in range(len(F)+1):
        a=tuple(ell for ell,(lo,hi) in D.items() if lo<=x<hi)
        b=tuple(sorted({t[0] for t in cuts[x]}))
        assert a==b
        active.append(a)
    groups=1+sum(s!=t for s,t in zip(active,active[1:]))
    d=sum(lo<hi for lo,hi in D.values())
    assert groups<=2*d+1
    return groups,d,max(map(len,cuts.values()),default=0)

markers=checks=deletions=0
for m in (1,2,3,9,30,80):
    F=cnf([[-m]]);G=F+marker+marker*20
    ok,out,R,C=trace(e,G)
    assert ok and out=='0'*m and V(G,out)
    groups,d,c=ranges(G,R,C);assert c<=4;checks+=len(G)+1
    strip=len(F)+len(marker)
    levels={x[0] for pos in range(strip+1,len(G)) for x in C[pos]}
    assert levels=={m}
    sig={}
    for j in range(1,20):
        at=strip+24*j;key=tuple(C[at])
        if key in sig:
            G2=G[:sig[key]]+G[at:]
            ok2,o2,_,_=trace(e,G2);assert ok2 and o2==out and V(G2,o2)
            deletions+=1;break
        sig[key]=at
    markers+=1

rng=Random(432)
for trial in range(50):
    # A recurrent nonmonotone, wall-halting native table with many actual append levels.
    def zig(s,i,a,b):
        if i==3:return 3,a,b,1,1,1,0
        if i==0:return 1,a,b,2,1,1,0
        return (s+1)%3,a,b,0 if s==0 else 2,1,1,1 if s==1 and i==1 else 0
    f=''.join(rng.choice('01') for _ in range(50));z=table(3,zig)
    ok,out,R,C=trace(z,f);assert ok
    ranges(f,R,C);checks+=len(f)+1
print('marker entry profiles',q0*9,'unbounded-name examples',markers,'annotated deletions',deletions,'cut-range comparisons',checks)
