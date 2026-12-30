from math import factorial, comb, prod, ceil
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"C2001_C2008"/"G2004"))
import packed_q as P

def vp(n,p):
    if n==0:return float('inf')
    k=0
    while n%p==0:n//=p;k+=1
    return k

def w(nodes,j):
    return Q(1,prod(nodes[j]-x for i,x in enumerate(nodes) if i!=j))
def pol(c,x):return sum(y*x**i for i,y in enumerate(c))
def delta(y):
    while len(y)>1:y=[b-a for a,b in zip(y,y[1:])]
    return y[0]

signed=0
for m in range(0,7):
    for nd in combinations(range(-4,6),m+1):
        weights=[w(nd,j) for j in range(m+1)]
        assert all(sum(wj*x**k for wj,x in zip(weights,nd))==(k==m) for k in range(m+1))
        for p in (2,3,5,7):
            loss=max(vp(c.denominator,p)-vp(c.numerator,p) for c in weights)
            assert loss>=vp(factorial(m),p)
        signed+=1
print("signed_integer_node_schemes",signed)
precision=0
for m in range(1,33):
    ws=[(-1)**(m-j)*comb(m,j) for j in range(m+1)]
    assert sum(map(abs,ws))==2**m
    assert ws[-1]==1
    for p in (2,3,5,7):
        k=vp(factorial(m),p)
        v=p**(k+6)
        errors=[0]*m+[v]
        assert vp(sum(a*b for a,b in zip(ws,errors)),p)==k+6
        assert sum(a*b for a,b in zip(ws,errors))//p**k==p**6
        precision+=1
print("optimal_precision_endpoints",precision)

# Actual physical old Q with genuine full traces and original raw parser.
# Fixed simple always-YES target. Independent legal distinct raw keys.
def machine():
    rows=[]
    for a in range(4):
        for z in product(range(3),repeat=5):
            rows.append(P.N.Row(1,(0,0,0,0,0,1,1,1,1,1,1)))
    return P.N.serialize(rows,1,5)
E=machine(); parsed=P.N.parse(E,5)
assert parsed is not None
def replies(clauses,n):
    F=P.N.encode_formula(clauses)
    q,rr=parsed
    M=P.N.Machine(F,5,q,lambda s,a,z:rr[P.N.scan_index(s,a,z)])
    R=[P.snap(M)]
    while M.s<q:M.step();R.append(P.snap(M))
    assert M.s==q
    total=0
    for a in product((0,1),repeat=n):
        c=P.build(E,F,R,2,a)
        chk=P.check_q(E,P.mark(F),P.mark((1,1)),P.mark((0,)*n),c,parsed)
        assert chk==P.N.raw_verify(F,a)
        total+=chk
    return total
forms=[
    (((0,1),),),
    (((0,1),(1,1)),),
    (((0,1),),((0,0),)),
    (((0,1),(0,0)),((1,1),(1,0))),
    (((0,0),(1,1)),((0,1),(1,0))),
    (((1,1),),((0,1),(0,0))),
]
counts=[replies(f, max(i for cl in f for i,_ in cl)+1) for f in forms]
assert counts==[1,3,0,4,2,2],counts
cases=0
for ix in combinations(range(len(forms)),3):
    c=[1]
    for i in ix:c.append(c[-1]*counts[i])
    d=len(c)-1
    for N in range(1,7):
        m=d*N
        # Contracted genuine independent-prefix history tensor; evaluate and power.
        ys=[pol(c,j)**N for j in range(m+1)]
        assert delta(ys)==factorial(m)*c[-1]**N
        for p in (2,3,5,7):
            h=4                  # counts are <=4^3; use actual upper bound below
            while p**h<=max(c):h+=1
            H=pol(c[::-1],p**h)
            assert (vp(H**N,p)>=N*h)==(c[-1]==0)
        for k in range(1,N+1):
            if N%k:continue
            r=N//k
            sk=delta([pol(c,j)**k for j in range(d*k+1)])
            assert sk**r==factorial(d*k)**r*c[-1]**N
        cases+=1
print("actual_oldQ_reply_counts",counts,"actual_prefix_tensor_power_cases",cases)
# Nonlinear floor shortcut: exact integral rank-one numerator, full rank output.
ranks=0
for n in range(1,129):
    M=4*n*n+1
    x=[n+i for i in range(n)]
    y=[(M+n+j-1)//(n+j) for j in range(n)]
    B=[[a*b//M for b in y] for a in x]
    assert all(B[i][j]==(i>=j) for i in range(n) for j in range(n))
    ranks+=1
print("floor_rank_explosion",ranks)
