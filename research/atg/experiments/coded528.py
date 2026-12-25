"""Cyclic fresh-unit tags on actual serialized native success histories."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from math import prod
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V,parse
P=cnf([[1,-1]]);T=cnf([[1,-1,1]])
def pad(n):
    b=next(b for b in range(8) if (n-33*b)%24==0 and n>=33*b)
    return T*b+P*((n-33*b)//24)
F=cnf([[-1]]);m=1;d=2;C=1;h=2*d*(2*C+1);L=R=480;N=1200
# Source stores only first two signs per side, not the repeated copies.
# Outputs prefix at initial sentinel, one forced bit pre-cut, the rest at wall.
positions=[len(F)+6,len(F)+len(cnf([[2]]))+6,L+6,L+len(cnf([[3]]))+6]
last=positions[-1]+1
states=[]
for p in range(last+1):
    j=sum(s<=p for s in positions)
    states.extend(('scan',p,a) for a in product((0,1),repeat=j))
states.extend(('out',a,j) for a in product((0,1),repeat=4) for j in range(2,h))
ids={z:i for i,z in enumerate(states)};q=len(states)
def forced(a):
    return (a[0],a[2],a[1],a[3])*(2*C+1)
def row(s,i,a,b):
    st=states[s]
    if st[0]=='scan':
        _,p,x=st
        if i==0:return 0,a,b,2,1,1,1
        if i==3:
            if len(x)!=4:return q+1,a,b,1,1,1,0
            return ids[('out',x,2)],a,b,1,1,1,1+forced(x)[1]
        p=min(p+1,last);emit=0
        if p in positions:
            x=x+(2-i,)
            if p==positions[0]:emit=1+x[0]
        return ids[('scan',p,x)],a,b,2,1,1,emit
    _,x,j=st
    return (q if j==h-1 else ids[('out',x,j+1)]),a,b,1,1,1,1+forced(x)[j]
e=table(q,row);q,rs=read_table(e)
def runhist(G):
    raw=[0]+[int(v)+1 for v in G]+[3];i=s=0;out='';visits=[''];cuts=[]
    for _ in range((len(G)+2)**2):
        z,a,b,di,dj,dk,x=rs[((s*4+raw[i])*3)*3]
        j=min(len(raw)-1,max(0,i+di-1))
        if x:out+=str(x-1);visits[-1]+=str(x-1)
        if z<q and (i<=L)!=(j<=L):cuts.append(z);visits.append('')
        i,s=j,z
        if s>=q:break
    assert s==q and V(G,out)
    pos=0
    for k,word in enumerate(visits):
        before=max(0,pos-m);pos+=len(word);after=max(0,pos-m)
        if after-before>=2*d:
            return out,tuple(cuts),k,after%(2*d),word[-2*d:]
    raise AssertionError('no long visit')
def decode(block,phase,d):
    # Last position progress is phase; start phase identical at length 2d.
    a=['?']*(2*d)
    for j,v in enumerate(block):a[(phase+j)%(2*d)]=v
    return tuple(map(int,a[::2])),tuple(map(int,a[1::2]))
Gset=set();groups=defaultdict(list)
for x,y in product(product((0,1),repeat=d),repeat=2):
    A=F+cnf([[(m+1+2*j)*(1 if x[j%d] else -1)] for j in range(h//2)])
    B=cnf([[(m+2+2*j)*(1 if y[j%d] else -1)] for j in range(h//2)])
    G=A+pad(L-len(A))+B+pad(R-len(B))+pad(N-L-R)
    assert len(G)==N and parse(G)[1]==m+h
    witness='0'+''.join(str(v) for v in (x[0],y[0],x[1],y[1])*(2*C+1))
    assert V(G,witness) and G not in Gset;Gset.add(G)
    out,sig,i,p,blk=runhist(G)
    assert out==witness and decode(blk,p,d)==(x,y)
    groups[sig,i,p].append((x,y,blk))
for (_,i,_),items in groups.items():
    local_idx=i%2
    by=defaultdict(set)
    for x,y,blk in items:
        tag=(x,y)[local_idx];by[tag].add(blk)
    assert all(len(v)==1 for v in by.values())
    assert len(items)<=2**d
# All cyclic phase offsets, including suffix-prefix straddle with arbitrary
# prefix before the chosen last block; phase decode must recover both tags.
for dd in range(1,5):
    for xx,yy in product(product((0,1),repeat=dd),repeat=2):
        cycle=''.join(str(v) for ab in zip(xx,yy) for v in ab)
        for pp in range(2*dd):
            block=(cycle*2)[pp:pp+2*dd]
            assert decode(block,pp,dd)==(xx,yy)
def falling(C,a):return prod(range(C-a+1,C+1))
def palette(C):return sum(falling(C,(j+1)//2)*falling(C,j//2) for j in range(2*C+1))
for C,k in [(1,1),(2,8),(3,32),(6,10000),(20,1234)]:
    dd=1;TC=palette(C)
    while 2**(2*dd-1)<k or 2**dd<=2*TC*(2*C+1)*(2*dd):dd+=1
    hh=2*dd*(2*C+1);K=2**(2*dd)
    assert 2*TC*(2*C+1)*(2*dd)*2**dd<K and k<=K//2
    oldh=2
    while oldh<=2*C+1 or 2**(oldh-1)<k or 2**((oldh-2*C-1)//4)<=2*(2*C+1)*(C*(oldh+1))**(2*C):
        oldh+=2
    assert 2*dd<oldh
    print(f'C={C},k={k}: new independent bits {2*dd}, repeated names {hh}; old independent bits/names {oldh}; physical trial k not K.')
print('actual native positive repeated-tag cube',len(Gset),'actual transcript/phase groups',len(groups),'all cyclic phases checked')
