"""Finite noncryptographic inversion-Cook and actual raw Val controls.
No toy cryptographic security or actual global O timing claim.
"""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

# One circuit with m input wires, fixed gates, output pairs; deliberately
# many-to-one on some images. Actual input name order gives inverse lift.
def make(m):
    gates=[];outputs=[]
    for j in range(0,m-1,2):
        gates.append((j,j+1,'AND'));outputs.append(m+len(gates)-1)
        gates.append((j,j+1,'XOR'));outputs.append(m+len(gates)-1)
    if m%2:outputs.append(m-1)
    return gates,outputs

def op(a,b,k):
    return a&b if k=='AND' else a^b

def forward(m,x):
    G,O=make(m);w=list(x)
    for i,j,k in G:w.append(op(w[i],w[j],k))
    return tuple(w[i]for i in O),tuple(w)

def cnf(m,y,pad):
    G,O=make(m);clauses=[]
    for z,(i,j,k) in enumerate(G,m):
        for a,b in product((0,1),repeat=2):
            c=1-op(a,b,k)
            clauses.append([(i,1-a),(j,1-b),(z,1-c)])
    clauses += [[(i,v)]for i,v in zip(O,y)]
    # Ensure all input names represented, incl unused.
    clauses += [[(i,0),(i,1)]for i in range(m)]
    clauses += [[(0,0),(0,1)]]*pad
    return N.encode_formula(clauses),m+len(G)

lift=checked=project=aliases=0
for m in range(1,7):
    images={}
    for x in product((0,1),repeat=m):
        y,w=forward(m,x)
        images.setdefault(y,[]).append(x)
        F,n=cnf(m,y,0)
        assert len(w)==n and N.raw_verify(F,w);lift+=1
        for p in (1,3,7):
            Qraw,n2=cnf(m,y,p)
            assert n2==n and len(Qraw)==len(F)+24*p and N.raw_verify(Qraw,w)
            aliases+=1
    # Exhaust all primitive assignments and independently compare exact
    # inverse circuit valuation, including multiple input preimages.
    G,O=make(m)
    for y in images:
        F,n=cnf(m,y,2)
        for w in product((0,1),repeat=n):
            yy,ww=forward(m,w[:m])
            expect=(yy==y and ww==w)
            actual=N.raw_verify(F,w);assert expect==actual;checked+=1
            if actual:
                assert w[:m] in images[y]
                project+=1
print('actual inversion raw witness lifts / aliases / Val / decoded preimages',lift,aliases,checked,project)

# Tiny finite sparse-menu surgery of a toy map, all old and tagged images
# and projected inversion successes. No security claim.
tests=0
for m in range(2,7):
    X=tuple(product((0,1),repeat=m))
    menu=set(X[:m+1])
    f=lambda x: forward(m,x)[0]
    fp=lambda x:(0,x) if x in menu else (1,f(x))
    old={};new={}
    for x in X:old.setdefault(f(x),x);new.setdefault(fp(x),x)
    for x in X:
        z=new[fp(x)]
        assert fp(z)==fp(x)
        if x not in menu:
            assert f(z)==f(x) and z not in menu
        else:assert z==x
        tests+=1
print('finite sparse menu tagged projection tests',tests)

# Integer canonical cutoff identities (no allocation of huge seed lists).
ar=0
for a in range(0,257):
    L=(a+1).bit_length()
    p=1<<L
    assert a+2<=p<2*(a+2)
    for C in range(2,13):
        m=C*L
        assert m%C==0 and (1<<(m//C))==p
        assert (1<<m)<=(a+2)**(2*C)
        for d in (1,2,3):
            k=3;s=2
            if s*k*d<=C:
                assert (1<<(k*L*d*s))<=1<<(C*L)
            ar+=1
print('canonical exponential cutoff/payment arithmetic controls',ar)
