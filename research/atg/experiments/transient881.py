#!/usr/bin/env python3
"""Finite stratified budget and actual native checkpoint/suffix replay control."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table
budget_cases=0
for r in range(12,200):
    for c in (3,7,12):
        a=r//c
        cost=sum(2**l*2**(r-c*l) for l in range(a+1))
        assert cost<2**(r+1)
        b=(3*r+4*c-1)//(4*c)  # ceil((1-delta)*r/c), delta=1/4
        if b<=a:
            assert sum(2**l for l in range(b,a+1))<2**(a+1)
            assert all(4*(r-c*l)<=r for l in range(b,a+1))
        budget_cases+=1

# Literal small physical trial template: each known checkpoint ordinal is a
# native state. Write a finite irregular temporary pattern, go to its true
# fixed endpoint, erase in reverse, return work heads to origin, next cp.
# E prefix state block performs a real input probe and rewind then jumps P.
words=[(l,p) for l in range(4) for p in product((0,1),repeat=l)]
states=[];rows={};cp=[]
def add(tag):
    s=len(states);states.append(tag);return s
def setrow(s,d,wa=None,wb=None,di=1,da=1,db=1,x=0):
    def act(i,a,b):return d,(a if wa is None else wa),(b if wb is None else wb),di,da,db,x
    rows[s]=act
start=add('prefix:right');rew=add('prefix:left')
for j,(l,p) in enumerate(words):
    c0=add(('cp',j));cp.append(c0)
    w=len(p)+1+(sum(p)%2)
    onward=[add(('write',j,i)) for i in range(w)]
    backward=[add(('erase',j,i)) for i in range(w)]
    setrow(c0,onward[0])
    for i,s in enumerate(onward):
        setrow(s,onward[i+1] if i+1<w else backward[0],wa=1+(i%2),wb=2,da=2 if i+1<w else 1,db=2 if i+1<w else 1)
    for i,s in enumerate(backward[:-1]):
        setrow(s,backward[i+1],wa=0,wb=0,da=0,db=0)
    # final backward row links at construction end.
    if j:
        setrow(prev,c0,wa=0,wb=0)
    prev=backward[-1]
q=len(states)
setrow(prev,q+1,wa=0,wb=0)
setrow(start,rew,di=2);setrow(rew,cp[0],di=0)
E=table(q,lambda s,i,a,b:rows[s](i,a,b));parsed=read_table(E);assert parsed and parsed[0]==q
def simulate(F,s=0):
    tape=[0]+[int(c)+1 for c in F]+[3]
    A={};B={};i=j=k=0;out='';H=[]
    while s<q:
        H.append((s,i,j,k,tuple(sorted((t,v) for t,v in A.items() if v)),tuple(sorted((t,v) for t,v in B.items() if v)),out))
        ns,wa,wb,di,dj,dk,x=parsed[1][((s*4+tape[i])*3+A.get(j,0))*3+B.get(k,0)]
        A[j]=wa;B[k]=wb;i=min(len(tape)-1,max(0,i+di-1))
        j=max(0,j+dj-1);k=max(0,k+dk-1)
        if x:out+=str(x-1)
        s=ns
    H.append((s,i,j,k,tuple(sorted((t,v) for t,v in A.items() if v)),tuple(sorted((t,v) for t,v in B.items() if v)),out))
    return H
F='01'*40;H=simulate(F);assert len(H)-1<(len(F)+2)**2
assert H[-1][0]==q+1 and H[-1][-1]==''
for c0 in cp:
    hits=[i for i,row in enumerate(H) if row[0]==c0];assert len(hits)==1
    u=hits[0];assert H[u][1:]==(0,0,0,(),(),'')
    assert simulate(F,c0)==H[u:]
print('E881',budget_cases,'budget cases,',len(cp),'actual native checkpoint-to-terminal suffix replays,',len(H)-1,'literal elapsed rows PASS')
