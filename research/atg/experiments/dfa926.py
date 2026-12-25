#!/usr/bin/env python3
"""Finite DFA splice, cyclic run, actual target-product and 36-row native controls."""
from itertools import product
from pathlib import Path
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run
rng=random.Random(926)
def path(T,s,x):
    out=[s]
    for bit in x:out.append(T[int(bit)][out[-1]])
    return out
def L(x):
    a=x.count('0');return x=='0'*a+'1'*a
splice=0
for m in range(1,14):
    for _ in range(20):
        T=[[rng.randrange(m) for _ in range(m)] for j in range(2)]
        s=rng.randrange(m); x='0'*m+'1'*m; H=path(T,s,x)
        i,j=next((i,j) for i in range(m+1) for j in range(i+1,m+1) if H[i]==H[j])
        y=x[:i]+x[j:];H2=H[:i+1]+H[j+1:]
        assert H2==path(T,s,y) and H2[-1]==H[-1] and not L(y);splice+=1
cyclic=0
for h in range(1,22):
    f=list(range(h+1));rng.shuffle(f)
    T=[[0]*(h+1) for j in range(2)]
    for j in range(h+1):
        T[0][f[j]]=f[(j+1)%(h+1)];T[1][f[j]]=f[(j-1)%(h+1)]
    for a,b in product(range(h+1),repeat=2):
        H=path(T,f[0],'0'*a+'1'*b)
        want=[f[t if t<=a else 2*a-t if t<=2*a else h+1+2*a-t] for t in range(a+b+1)]
        assert H==want and (H[-1]==f[0])==(a==b);cyclic+=1
def make(h,k,T,s,X):
    states=list(product(range(h+1),range(h+1),range(k),range(3)))+[None]
    start=(0,0,s,0);states.remove(start);states.insert(0,start)
    idx={v:i for i,v in enumerate(states)}
    def move(v,bit):
        if v is None:return None
        i,b,r,g=v
        if i==h:return None
        g=(2 if g==2 or (g==1 and bit==0) else max(g,bit))
        return(i+1,(b+1-2*bit)%(h+1),T[int(X[i])][r],g)
    def acc(v):return v is not None and v[1]==0 and v[3]!=2
    graph=[[idx[move(v,d)] for v in states] for d in (0,1)]
    return states,graph,acc
project=0; native=0
for h in range(1,7):
    k=3; T=[[rng.randrange(k) for _ in range(k)] for j in range(2)]
    s=rng.randrange(k);X=''.join(rng.choice('01') for _ in range(h))
    st,G,acc=make(h,k,T,s,X);m=len(st)
    for n in range(h+3):
        for y in map(''.join,product('01',repeat=n)):
            H=path(G,0,y);ans=acc(st[H[-1]])
            if n<=h:assert ans==L(y)
            if ans!=L(y):
                assert n>h and [st[i][2] for i in H[:h+1]]==path(T,s,X);project+=1
    def row(v,i,a,b):
        if i==0:return(0,a,b,2,1,1,0)
        if i==3:return(m+(not acc(st[v])),a,b,1,1,1,0)
        return(G[i-1][v],a,b,2,1,1,0)
    E=table(m,row);assert read_table(E)[0]==m
    for y in ('','01','10','0'*h+'1'*h,X):
        ans,out,t=run(E,y)
        assert ans==acc(st[path(G,0,y)[-1]]) and not out and t==len(y)+2;native+=1
print('PASS',splice,'splices;',cyclic,'cyclic traces;',project,'actual projected errors;',native,'native exact terminal runs')
