#!/usr/bin/env python3
"""Exact finite NFA reach, layered CONN, hard-product projections and path splices."""
import random,itertools
rng=random.Random(933)
def reach(T,I,X):
    R=[set(I)]
    for c in X:R.append(set().union(*(T[int(c)][r] for r in R[-1])))
    return R
def back(T,R,X,f):
    P=[f]
    for t in reversed(range(len(X))):
        P.append(min(r for r in R[t] if P[-1] in T[int(X[t])][r]))
    return P[::-1]
def validpath(T,I,X,P):
    return len(P)==len(X)+1 and P[0] in I and all(P[t+1] in T[int(c)][P[t]] for t,c in enumerate(X))
def lang(X):return X=='0'*X.count('0')+'1'*X.count('0')
def make(T,I,X,single):
    k=len(T[0]);h=len(X);dummy=k;sink=('sink',);start=('start',)
    states=list(itertools.product(range(h+1),range(h+1),range(3),range(k+1)))+[sink]
    if single:states.append(start)
    J={v:i for i,v in enumerate(states)}
    def move(v,d):
        if v==sink:return {sink}
        if v==start:
            nxt={r2 for r in I for r2 in T[int(X[0])][r]}|{dummy}
            return {(1,(1-2*d)%(h+1),d,r2) for r2 in nxt}
        i,b,g,r=v
        if i==h:return {sink}
        g2=2 if g==2 or (g==1 and d==0) else max(g,d)
        nxt={dummy} if r==dummy else T[int(X[i])][r]
        return {(i+1,(b+1-2*d)%(h+1),g2,v2) for v2 in nxt}
    def accept(v):return v==start or (v!=sink and v[1]==0 and v[2]!=2)
    T2=[[{J[u] for u in move(v,d)} for v in states] for d in (0,1)]
    I2={J[start]} if single else {J[(0,0,0,r)] for r in I|{dummy}}
    A2={J[v] for v in states if accept(v)}
    return states,T2,I2,A2
def layered(T,I,X):
    k=len(T[0]);h=len(X);nodes=[None]+list(itertools.product(range(h+1),range(k)))
    J={v:i for i,v in enumerate(nodes)}
    adj=[{J[(0,r)] for r in I}]
    for t,r in nodes[1:]:
        adj.append({J[(t+1,u)] for u in T[int(X[t])][r]} if t<h else set())
    Y=[{0}]
    for _ in nodes:Y.append(Y[-1]|set().union(*(adj[v] for v in Y[-1])))
    return [{r for r in range(k) if J[t,r] in Y[t+1]} for t in range(h+1)]
cases=proj=splice=paths=closed=0
for h in range(1,7):
  for z in range(8):
    k=4
    T=[[{r for r in range(k) if rng.random()<0.4} for _ in range(k)] for d in range(2)]
    I={r for r in range(k) if rng.random()<0.5}
    X=''.join(rng.choice('01') for _ in range(h))
    want=reach(T,I,X);assert layered(T,I,X)==want
    for t in range(h+1):
        for f in want[t]:
            P=back(T,want[:t+1],X[:t],f)
            assert validpath(T,I,X[:t],P) and P[-1]==f;paths+=1
    for single in (False,True):
        st,T2,I2,A2=make(T,I,X,single)
        for n in range(h+3):
            for y in map(''.join,itertools.product('01',repeat=n)):
                R=reach(T2,I2,y);answer=bool(R[-1]&A2)
                if n<=h:assert answer==lang(y)
                if answer!=lang(y):
                    assert n>h and not answer
                    R2=[{st[i][3] for i in R[t] if st[i] not in (('start',),('sink',)) and st[i][3]<k} for t in range(h+1)]
                    if single:R2[0]=I
                    assert R2==want;proj+=1
                cases+=1
        # Sound but inexact rejecting closed superset: all real target coordinates
        # with the actual deterministic prefix base, then sink.
        y='0'*(h+1)+'1'*(h+1);R=reach(T2,I2,y)
        C=[set(R[0])]
        for t in range(1,h+1):
            v=next(st[i] for i in R[t] if st[i][3]==k)
            C.append({i for i,u in enumerate(st) if len(u)==4 and u[:3]==v[:3]})
        C += [set(R[-1])]*(len(y)-h)
        assert not C[-1]&A2 and I2<=C[0]
        assert all(set().union(*(T2[int(y[t])][i] for i in C[t]))<=C[t+1] for t in range(len(y)))
        if any(C[t]!=R[t] for t in range(1,h+1)):closed+=1
for m in range(1,13):
    for _ in range(12):
        T=[[{r for r in range(m) if rng.random()<0.5} for j in range(m)] for d in range(2)]
        I={0};X='0'*m+'1'*m;R=reach(T,I,X)
        if not R[-1]:continue
        f=next(iter(R[-1]));P=back(T,R,X,f)
        i,j=next((i,j) for i in range(m+1) for j in range(i+1,m+1) if P[i]==P[j])
        y=X[:i]+X[j:];P2=P[:i+1]+P[j+1:]
        assert validpath(T,I,y,P2) and P2[-1]==f and not lang(y);splice+=1
print('PASS',cases,'actual product verdicts;',proj,'long exact target-array recoveries;',paths,'genuine backtracks;',splice,'splices;',closed,'sound inexact closure examples')
