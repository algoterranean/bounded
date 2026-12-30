"""Finite switch/moment controls, not a check of asymptotic PC lower bounds."""
from itertools import product, combinations
from pathlib import Path
from fractions import Fraction
import random,sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
from native_wrapper1130 import encode_formula,raw_verify
R=random.Random(1275)

# Two tiny contradictory branches, with a separate local switch t=2.
U=[((2,False),(0,True)),((2,False),(0,False)),
   ((2,True),(1,True)),((2,True),(1,False))]
assert not any(raw_verify(encode_formula(U),a) for a in product((0,1),repeat=3))

def decorate(V,n):
    z=n+3
    return ([((z,True),)+tuple(C) for C in V]
            +[((z,True),(i,False)) for i in range(n,n+3)]
            +[((z,False),)+tuple((i+n,p) for i,p in D) for D in U]
            +[((z,False),(i,False)) for i in range(n)])
controls=0
for n in range(0,5):
  for _ in range(30):
    V=[((i,True),(i,False)) for i in range(n)] # explicit capacity, no gaps
    if n:
      for _c in range(R.randrange(8)):
        V.append(tuple((R.randrange(n),bool(R.getrandbits(1))) for _j in range(1+R.randrange(3))))
    vraw=encode_formula(V);fraw=encode_formula(decorate(V,n))
    for a in product((0,1),repeat=n+4):
      expected=raw_verify(vraw,a[:n]) and a[n:]==(0,0,0,0)
      assert raw_verify(fraw,a)==expected;controls+=1
print(f'{controls} genuine raw witness-bijection controls.')

# Toy K_5 odd-charge parity system. Its degree-4 moments illustrate the
# cut-class construction; no asymptotic expansion estimate claimed for n=5.
n=5;edges=list(combinations(range(n),2));m=len(edges)
def cut(S):return frozenset(i for i,(u,v) in enumerate(edges) if (u in S)!=(v in S))
mu={}
for k in range(3):
    for S in combinations(range(n),k):
        c=cut(S);assert c not in mu
        mu[c]=(-1)**k
mons=[frozenset(s) for k in range(3) for s in combinations(range(m),k)]
M=[[mu.get(A^B,0) for B in mons] for A in mons]
assert M[0][0]==1 and all(M[i][i]==1 for i in range(len(mons)))
# Moment matrix is PSD when every nonzero block has consistent signs.
controls=0
for i in range(len(mons)):
  for j in range(len(mons)):
    for k in range(len(mons)):
      if M[i][j] and M[j][k]:assert M[i][k]==M[i][j]*M[j][k]
      controls+=1
assert M[0][1]==0 and M[0][0]*M[1][1]-M[0][1]**2==1 # rank >= 2
for v in range(n):
    star=list(cut((v,)));assert mu[frozenset(star)]==-1
    for a in product((-1,1),repeat=len(star)):
      sign=1
      for ai in a:sign*=ai
      if sign!=1:continue # forbidden even-parity local pattern
      expectation=Fraction(0)
      for k in range(len(star)+1):
        for S in combinations(range(len(star)),k):
          coeff=1
          for j in S:coeff*=a[j]
          expectation+=Fraction(coeff*mu.get(frozenset(star[j] for j in S),0),2**len(star))
      assert expectation==0;controls+=1
print(f'{controls} toy cut-equivalence/forbidden-clause moment checks; explicit non-rank-one matrix.')
