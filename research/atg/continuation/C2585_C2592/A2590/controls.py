"""Exact explicit characteristic-two small-bias multiset and real historical
marked CNF singleton-subpack acceptance. No SAT oracle or ambient heuristic."""
from pathlib import Path
import sys,itertools
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N

def polyrem(x,f):
    while x and x.bit_length()>=f.bit_length():x^=f<<(x.bit_length()-f.bit_length())
    return x

def irreducible(s):
    for f in range((1<<s)+1,1<<(s+1),2):
        if all(polyrem(f,d)!=0 for k in range(1,s//2+1)
               for d in range(1<<k,1<<(k+1))):
            return f
    raise AssertionError

def mul(a,b,f,s):
    x=0
    for _ in range(s):
        if b&1:x^=a
        b>>=1;a<<=1
        if a>>s:a^=f
    return x

def trace(a,f,s):
    x=a
    for _ in range(1,s):a=mul(a,a,f,s);x^=a
    assert x in (0,1)
    return x

def histogram(B,k):
    s=(B*(1<<(k+1))-1).bit_length();q=1<<s;f=irreducible(s)
    # explicit all q^2 seeds, y*t_j through field multiplication table
    tr=[trace(a,f,s) for a in range(q)]
    hist=[0]*(1<<B)
    for x in range(q):
        powers=[1]
        for j in range(1,B):powers.append(mul(powers[-1],x,f,s))
        for y in range(q):
            u=sum(tr[mul(y,a,f,s)]<<j for j,a in enumerate(powers))
            hist[u]+=1
    assert sum(hist)==q*q
    fw=hist.copy()
    w=1
    while w<len(fw):
        for j in range(0,len(fw),2*w):
            for i in range(j,j+w):
                a,b=fw[i],fw[i+w];fw[i],fw[i+w]=a+b,a-b
        w*=2
    assert fw[0]==q*q
    assert all(abs(v)<=(B-1)*q for v in fw[1:])
    return hist,q

def cnf(cs):return bytes(Q.mark(N.encode_formula(cs)))
def wit(a,n):return bytes(Q.mark(tuple((a>>i)&1 for i in range(n))))
def parity(x):return x.bit_count()%2
# Literal pairwise XOR clauses; bit witness needs full width fixed by tautology.
def affine_formula(n,eqs):
    cs=[[(n-1,True),(n-1,False)]]
    for i,j,z in eqs:
        for a,b in itertools.product((0,1),repeat=2):
            if a^b!=z:cs.append([(i,1-a),(j,1-b)])
    return cnf(cs)

def mask_constraints(j,b,eqs):
    return [(1<<0,j&1),(1<<1,j>>1)] + [((1<<(2+i))|(1<<(2+h)),z) for i,h,z in eqs]

# 4 roster occurrences: 3 satisfiable affine languages, one literal contradiction.
n=5;B=2+n;k=4
hist,q=histogram(B,k)
# independent random affine equations, including non-coordinate equations
eqs=[[(0,1,1)],[(1,4,0),(0,3,1)],[(0,2,0),(2,4,1)]]
F=[affine_formula(n,e) for e in eqs]
H=cnf([[(0,True)],[(0,False)]])
F.append(H)
# Old checker is fully ambient sound on this fixture.
def R(f,c):return f==H and c==b'\x01'
hits=[0]*len(F);uniform=[0]*len(F);checks=0
for tape in range(1<<B):
    row=tape&3
    if row<3:
        W=wit(tape>>2,n)
        good=bool(Q.val(F[row],W))
        constraints=mask_constraints(row,B,eqs[row])
    else:
        good=R(F[row],b'\x01') # singleton residual equality
        constraints=mask_constraints(row,B,[])
    # Real verified subpack is successful exactly when the affine conditions hold.
    assert good==all(parity(mask&tape)==v for mask,v in constraints)
    checks+=1
    if good:
        uniform[row]+=1
        hits[row]+=hist[tape]
assert all(h>0 for h in hits)
assert all(h*q*q>=q*q for h in hits)
assert uniform==[16,8,8,32]
# Exhaustively test all affine cosets of every pair of distinct nonzero masks (rank 2).
flats=0
for a in range(1,1<<B):
    for b in range(a+1,1<<B):
        sums=[0,0,0,0]
        for u,h in enumerate(hist):sums[parity(a&u)+2*parity(b&u)]+=h
        assert all(z>0 for z in sums)
        flats+=4
print("exact field seeds",q*q,"q",q,"B",B,"nonzero Fourier bias bounds",(1<<B)-1)
print("actual historical marked subpack/affine equivalence",checks,"per-row successful seed counts",hits)
print("rank-two arbitrary affine cosets hit",flats)
