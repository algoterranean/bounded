"""Exact p-adic one-sided rank and actual historical native Q calibration.
No cryptographic or unrestricted winning-source simulation.
"""
from fractions import Fraction as F
from itertools import combinations,product
from math import lcm
from pathlib import Path
import random

def vp(x,p):
    if not x:return 10**9
    x=F(x);a,b=abs(x.numerator),x.denominator;t=0
    while a%p==0:a//=p;t+=1
    while b%p==0:b//=p;t-=1
    return t

def rank(A):
    B=[list(map(F,row)) for row in A];k=0
    for j in range(len(B[0])):
        t=next((i for i in range(k,len(B)) if B[i][j]),None)
        if t is None:continue
        B[k],B[t]=B[t],B[k];a=B[k][j];B[k]=[v/a for v in B[k]]
        for i in range(k+1,len(B)):
            a=B[i][j]
            if a:B[i]=[v-a*w for v,w in zip(B[i],B[k])]
        k+=1
        if k==len(B):break
    return k

def determinant(A):
    B=[list(map(F,row)) for row in A];d=F(1);n=len(B)
    for k in range(n):
        t=next((i for i in range(k,n) if B[i][k]),None)
        if t is None:return F(0)
        if t!=k:B[k],B[t]=B[t],B[k];d=-d
        a=B[k][k];d*=a
        for i in range(k+1,n):
            b=B[i][k]/a
            if b:B[i]=[v-b*w for v,w in zip(B[i],B[k])]
    return d

def good_rows(A,p):
    n=len(A);r=rank(A);best=None
    for I in combinations(range(n),r):
      for J in combinations(range(n),r):
        M=[[A[i][j] for j in J] for i in I];d=determinant(M)
        if d and (best is None or vp(d,p)<best[0]):best=(vp(d,p),I,J,M,d)
    assert best is not None
    _,I,J,M,d=best
    for i in range(n):
      co=[]
      for k in range(r):
        C=[row.copy() for row in M];C[k]=[A[i][j] for j in J]
        c=determinant(C)/d;assert vp(c,p)>=0;co.append(c)
      assert all(sum(co[k]*A[t][j] for k,t in enumerate(I))==A[i][j] for j in range(n))
    return I

def residue(x,p,M):
    x=F(x);assert x.denominator%p!=0
    return x.numerator*pow(x.denominator,-1,M)%M

def inject(A,p):
    n=len(A)
    assert all(vp(A[i][j],p)>=1 for i in range(n) for j in range(i))
    assert all(vp(A[i][i],p)==0 for i in range(n))
    I=good_rows(A,p);r=len(I)
    hs=[max(0,-min(vp(a,p) for a in A[i])) for i in I]
    ms=[p**(h+1) for h in hs]
    residues=[[residue(a*p**h,p,m) for a in A[i]] for i,h,m in zip(I,hs,ms)]
    images=set()
    for c in product(range(p),repeat=n):
        x=tuple(sum(a*b for a,b in zip(row,c))%m for row,m in zip(residues,ms))
        assert x not in images;images.add(x)
    assert len(images)==p**n and n<=sum(h+1 for h in hs)
    return r,hs,len(images)

rng=random.Random(2298);cases=points=0
for p in (2,3,5):
  for n in range(2,5):
    for _ in range(3):
      A=[[F(rng.choice([i for i in range(1,p+1) if i%p])) if i==j else
          F(p*rng.randrange(-4,5),rng.choice([1,p+1])) if i>j else
          F(rng.randrange(-8,9),p**rng.randrange(3)) for j in range(n)]for i in range(n)]
      r,hs,m=inject(A,p);cases+=1;points+=m
print('random one-sided exact pivot/injection',cases,'vectors',points)
for primes in ((2,),(3,5),(2,3,5)):
    QP=1
    for p in primes:QP*=p
    groups=[2,3];n=sum(groups);g=[a for a,s in enumerate(groups) for _ in range(s)]
    A=[[F(QP)**(i-j) if g[i]==g[j] else F(0) for j in range(n)]for i in range(n)]
    D=lcm(*(a.denominator for row in A for a in row));assert D==QP**2
    for p in primes:
        r,hs,m=inject(A,p);assert r==2 and sum(hs)==3 and n==r+sum(hs)
        assert D%(p**((n+r-1)//r-1))==0
print('sharp row-specific block bounds and common denominator places PASS')

# Import exact historical ROOT2287 native compiler and Q framing. Restrict to
# its actual finite core language (diagnostic, not an arbitrary registered SAT
# candidate). Catalogue accepts every explicit core hit by a prior witness.
path=Path(__file__).resolve().parents[2]/'C2281_C2288/ROOT2287/control.py'
D={'__file__':str(path)}
exec(path.read_text().split('# Stages inspect actual full candidate code')[0],D)
N,Q=D['N'],D['Q'];U=D['U'];mark=Q.mark
n=3
cores=tuple(tuple(N.encode_formula([[(j,1),(j,1)] if j<i else [(j,0),(j,1)] for j in range(n)])) for i in range(1,n+1))
h=len(cores[0]);assert all(len(c)==h for c in cores)
D['cores']=cores;D['h']=h
tau=D['tau'];compile_dict=D['compile_dict'];replay=D['replay'];key=D['key']
stored=[];raw_rows=[];canonical=[];qbits=0;cross=0;not_q=0
def catalogue():
    B={}
    for c in cores:
        for w in stored:
            if Q.val(mark(c),mark(w)):B[c]=w;break
    return B
B=catalogue();E,ep=compile_dict(B);prevbits=0
for i,c in enumerate(cores):
    assert c not in B and all(not Q.val(mark(c),mark(w)) for w in stored)
    padding=(ep[0]+len(E)+prevbits)%3
    raw=c+tau*padding
    selected=(1,)*(i+1)+(0,)*(n-i-1)
    assert key(raw)==c and Q.val(mark(raw),mark(selected))
    z,_=replay(E,ep,raw,B);qbits+=len(z)
    assert not Q.decode(E,mark(raw),U,z,ep).yes
    assert not Q.qcheck(E,U,mark(raw),mark(selected),z,ep);not_q+=1
    assert all(not Q.val(mark(raw),mark(w)) for w in stored)
    stored.append(selected);B=catalogue();E,ep=compile_dict(B)
    z2,_=replay(E,ep,raw,B);qbits+=len(z2)
    rec=Q.decode(E,mark(raw),U,z2,ep);assert rec.yes
    extracted=tuple(Q.unmark(rec.assignment));assert extracted==selected
    assert Q.qcheck(E,U,mark(raw),mark(extracted),z2,ep)
    stored[-1]=extracted
    prevbits=len(z2);raw_rows.append(raw);canonical.append(c)
V=[]
for i,rawrow in enumerate(raw_rows):
    row=[]
    for j,w in enumerate(stored):
        a=int(Q.val(mark(rawrow),mark(w)));b=int(Q.val(mark(canonical[i]),mark(w)))
        assert a==b==int(i<=j);cross+=2;row.append(a)
    V.append(row)
assert V==[[1,1,1],[0,1,1],[0,0,1]]
# One-sided rank-one same lift from actual chronology. It does not approximate
# all Boolean valid entries, which is precisely the new lower-only scope.
A=[[F(6)**(i-j) for j in range(n)]for i in range(n)]
for p in (2,3):
    assert all(V[i][j] or vp(A[i][j],p)>=1 for i in range(n) for j in range(n))
    r,hs,m=inject(A,p);assert r==1 and hs==[n-1]
Dden=lcm(*(a.denominator for row in A for a in row));assert Dden==36
print('actual canonical native query catalogue sequence',n,'failed true NO challenges',not_q,
      'passing promoted YES',n,'Q bits',qbits,'raw/canonical crossed Val',cross,'cross matrix',V)
print('actual chronological rank-one two-prime denominator equality',Dden)
