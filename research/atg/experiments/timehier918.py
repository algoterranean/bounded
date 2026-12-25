#!/usr/bin/env python3
"""Actual 36-row native finite controls: diagonal verdict and PMM trie endpoint."""
from pathlib import Path
from itertools import product
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table
def frame(e,c,z=''):return '1'*len(e)+'0'+e+'1'*c+'0'+z
def trace(e,x,t):
    q,r=read_table(e);inp=[0]+[int(b)+1 for b in x]+[3]
    A={};B={};s=i=j=k=0;hist=[s]
    for _ in range(t):
        if s>=q:break
        idx=((s*4+inp[i])*3+A.get(j,0))*3+B.get(k,0)
        s,A[j],B[k],di,dj,dk,_=r[idx]
        i=min(len(inp)-1,max(0,i+di-1));j=max(0,j+dj-1);k=max(0,k+dk-1)
        hist.append(s)
    return s==q,s>=q,hist
def D(x,p=2):
    h=x.find('0')
    if h<=0 or len(x)<2*h+3:return False
    e=x[h+1:2*h+1];start=2*h+1;end=x.find('0',start)
    if end<=start or not read_table(e):return False
    c=end-start
    return not trace(e,x,c*(len(x)+2)**p)[0]
diag=0
for q in (1,2,3):
    for accept in (False,True):
        e=table(q,lambda s,i,a,b:(q+(not accept),a,b,1,1,1,0))
        for c in (1,3):
            for z in ('','01','101010'):
                x=frame(e,c,z)
                v,halt,_=trace(e,x,c*(len(x)+2)**2)
                assert halt and v!=D(x);diag+=1
rng=random.Random(918);short=long=0
for _ in range(18):
    W=4;h=3;ell=2
    perms=[]
    for j in range(ell):
        P=list(range(W));rng.shuffle(P);perms.append(P)
    prefixes=[''.join(w) for d in range(h+1) for w in product('01',repeat=d)]
    trie={w:i+1 for i,w in enumerate(prefixes)}
    off=1+len(prefixes);q=off+(ell+1)*W
    def trans(s,i,a,b):
        d=q+1;di=1
        if s==0:
            d=trie[''];di=2
        elif s<off:
            w=prefixes[s-1]
            if i==3:d=q if D(w) else q+1
            elif i in (1,2):
                if len(w)<h:d=trie[w+str(i-1)];di=2
                else:d=off
        else:
            layer,vertex=divmod(s-off,W)
            if layer<ell:d=off+(layer+1)*W+perms[layer][vertex]
        return d,a,b,di,1,1,0
    e=table(q,trans);assert read_table(e)
    for x in prefixes:
        value,halt,H=trace(e,x,(len(x)+2)**2)
        assert halt and value==D(x) and len(H)-1==len(x)+2;short+=1
    endpoint=0
    for P in perms:endpoint=P[endpoint]
    for x in ('0000','101010',frame(e,1,'01')):
        value,halt,H=trace(e,x,(len(x)+2)**2)
        assert halt and not value and H[h+2+ell]==off+ell*W+endpoint
        v1,halt1,H1=trace(e,x,2*(len(x)+2))
        assert halt1 and not v1 and H1[h+2+ell]==off+ell*W+endpoint
        if x.startswith('1'*len(e)+'0'+e):assert D(x)
        long+=1
print(f'timehier918 PASS: {diag} actual diagonal framed counterexamples; {short} exact short trie verdict traces; {long} genuine long PMM endpoint traces (also linear multiplier 2)')
