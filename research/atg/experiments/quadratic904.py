#!/usr/bin/env python3
"""Exact F2 quadratic Gauss counts, native residual masks and typed acquisition."""
from itertools import product
from pathlib import Path
from runpy import run_path
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V
rankq=run_path(str(Path(__file__).with_name('gram867.py')))['rankq']
rng=random.Random(904)
def add(a,b):return a^b
def mul(a,b):
    c=set()
    for x in a:
        for y in b:
            z=x|y
            if z in c:c.remove(z)
            else:c.add(z)
    return frozenset(c)
def val(f,z):return sum((z&m)==m for m in f)&1
def substitute(f,pins):
    out=set()
    for m in f:
        ok=True
        for i,b in pins.items():
            if m>>i&1:
                if not b:ok=False;break
                m^=1<<i
        if ok:
            if m in out:out.remove(m)
            else:out.add(m)
    return frozenset(out)
def gauss(f,active):
    active=set(active);factor=1
    while True:
        pair=next((m for m in f if m.bit_count()==2),None)
        if pair is None:
            if any(m for m in f):return 0
            return factor*(-1 if 0 in f else 1)*(1<<len(active))
        x=pair&-pair;y=pair^x
        L=frozenset(m^x for m in f if m&x and not m&y)
        M=frozenset(m^y for m in f if m&y and not m&x)
        g=frozenset(m for m in f if not(m&pair))
        f=g^mul(L,M);factor*=2
        active.remove(x.bit_length()-1);active.remove(y.bit_length()-1)
def polybasis(fs):
    piv={}
    for f in fs:
        f=frozenset(f)
        while f:
            m=max(f)
            if m in piv:f^=piv[m]
            else:piv[m]=f;break
    return list(piv.values())
def count(fs,s,pins={}):
    B=polybasis([substitute(f,pins) for f in fs]);D=len(B)
    active=[i for i in range(s) if i not in pins]
    out=0
    for bits in product((0,1),repeat=D):
        f=frozenset()
        for b,q in zip(bits,B):
            if b:f^=q
        out+=gauss(f,active)
    assert out%(1<<D)==0
    return out>>(D)
def acquire(quads,s):
    rank=polybasis(quads)
    out={}
    for y in product((0,1),repeat=len(rank)):
        eq=[f^(frozenset({0}) if b else frozenset()) for f,b in zip(rank,y)]
        N=count(eq,s)
        if not N:continue
        pins={}
        for j in range(s):
            pins[j]=0
            if count(eq,s,pins)==0:pins[j]=1
        z=sum(v<<j for j,v in pins.items())
        assert all(val(f,z)==0 for f in eq)
        out[y]=(N,z)
    return rank,out
def rand_poly(s):
    mons=[0]+[1<<i for i in range(s)]+[(1<<i)|(1<<j) for i in range(s) for j in range(i+1,s)]
    return frozenset(m for m in mons if rng.randrange(2))
gtests=0
for s in range(9):
    for _ in range(30):
        f=rand_poly(s)
        assert gauss(f,range(s))==sum((-1)**val(f,z) for z in range(1<<s))
        gtests+=1
n=states=0
for _ in range(60):
    s=rng.randrange(0,6);v=rng.randrange(1,6);names=[2*i+1 for i in range(v)]
    P={j:rand_poly(s) for j in names}
    # Undo coefficients via Boolean cube finite differences.
    for f in P.values():
        c=val(f,0);lin=[val(f,1<<i)^c for i in range(s)]
        recovered={0} if c else set()
        recovered|={1<<i for i,b in enumerate(lin) if b}
        recovered|={(1<<i)|(1<<j) for i in range(s) for j in range(i+1,s)
                    if val(f,(1<<i)|(1<<j))^val(f,1<<i)^val(f,1<<j)^c}
        assert recovered==f
    cs=[[rng.choice((-1,1))*rng.choice(names) for _ in range(rng.randrange(0,4))] for _ in range(rng.randrange(1,5))]
    cs += [[j,-j] for j in names]
    F=cnf(cs)
    eq=[[P[abs(v)]^(frozenset({0}) if v<0 else frozenset()) for v in C] for C in cs]
    allq=[q for e in eq for q in e]
    expected={};Gtrue=[]
    for z in range(1<<s):
        w={j:val(f,z) for j,f in P.items()}
        mask=tuple(int(all(val(q,z)==0 for q in e)) for e in eq)
        expected[mask]=expected.get(mask,0)+1
        Gtrue.append((1,)+mask)
    es=[[]]+eq
    G=[[count(a+b,s) for b in es] for a in es]
    assert G==[[sum(row[i]*row[j] for row in Gtrue) for j in range(len(es))] for i in range(len(es))]
    I=[]
    for col in range(len(es)):
        if rankq([[row[j] for j in I+[col]] for row in G])>len(I):I.append(col)
    assert I[0]==0 and len(I)==rankq(Gtrue)
    b=len(I)-1
    h=[count([q for i in range(b) if mask>>i&1 for q in es[I[i+1]]],s) for mask in range(1<<b)]
    for bit in range(b):
        for mask in range(1<<b):
            if not(mask>>bit&1):h[mask]-=h[mask|(1<<bit)]
    rank,out=acquire(allq,s);got={}
    for N,z in out.values():
        mask=tuple(int(all(val(q,z)==0 for q in e)) for e in eq)
        got[mask]=got.get(mask,0)+N
        w=''.join(str(val(P[j],z)) if j in P else '0' for j in range(1,names[-1]+1))
        assert V(F,w)==(not any(mask))
    assert got==expected and sorted(x for x in h if x)==sorted(expected.values())
    n+=1;states+=len(got)
# 40-bit nonenumerated seed space, one quadratic equation on 20 disjoint pairs.
s=40;f=frozenset((1<<j)|(1<<(j+1)) for j in range(0,s,2))
assert gauss(f,range(s))==(1<<20)
assert count([f],s)==((1<<40)+(1<<20))//2
print('E904',gtests,'exact Gauss sums',n,'native quadratic CNFs',states,'residual mask counts/seed V checks; high seed dimension 40 PASS')
