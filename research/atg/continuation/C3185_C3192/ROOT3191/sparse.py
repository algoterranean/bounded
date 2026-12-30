"""Exact finite restriction and matching-quotient controls for odd-field sparse lower bound.
No implementation of the external functional-PHP degree theorem."""
from itertools import product,combinations
from math import comb
from random import Random
def poly(terms,p):
 r={}
 for m,c in terms:
  m=tuple(sorted(m));r[m]=(r.get(m,0)+c)%p
 return {m:c for m,c in r.items()if c}
def add(P,Q,p):return poly(list(P.items())+list(Q.items()),p)
def mul(P,Q,p):return poly([(a+b,c*d)for a,c in P.items()for b,d in Q.items()],p)
def residuals(m,k,p):
 for a,b,c in product(range(m),repeat=3):
  yield poly([(((0,l,a),(1,l,b),(2,l,c)),1)for l in range(k)]+[((),-int(a==b==c))],p)
 for j,l,a in product(range(3),range(k),range(m)):
  x=(j,l,a)
  yield poly([((x,)*p,1),((x,),-1)],p)
def restrict(P,S,p):
 d={j:i for i,j in enumerate(S)}
 return poly([(tuple((mode,d[l],a)for mode,l,a in m),c)for m,c in P.items()if all(l in d for _,l,_ in m)],p)
def match(m):
 pairs=set((a,l)for _,l,a in m)
 if len({x for x,y in pairs})!=len(pairs)or len({y for x,y in pairs})!=len(pairs):return None
 return tuple(sorted(pairs))
def normal(P,p):return poly([(match(m),c)for m,c in P.items()if match(m)is not None],p)
def mmul(P,Q,p):
 def red(m):
  m=set(m)
  return tuple(sorted(m))if len({x for x,y in m})==len(m)==len({y for x,y in m})else None
 return poly([(red(a+b),c*d)for a,c in P.items()for b,d in Q.items()if red(a+b)is not None],p)
def main():
 rng=Random(3191);rst=norm=mulchecks=probchecks=0
 for p in (3,5,7):
  for m,k in ((3,2),(5,4),(7,6)):
   R=list(residuals(m,k,p))
   for i,P in enumerate(R):
    want={}
    if i<m**3:
     a,b,c=i//(m*m),(i//m)%m,i%m
     if a==b==c:want=poly([((),-1)]+[(((a,l),),1)for l in range(k)],p)
    assert normal(P,p)==want;norm+=1
   for S in combinations(range(k),k//2):
    L=list(residuals(m,len(S),p));assert [restrict(P,S,p)for P in R[:m**3]]==L[:m**3];rst+=m**3
    for j,l,a in product(range(3),range(k),range(m)):
     i=m**3+(j*k+l)*m+a;got=restrict(R[i],S,p)
     want=L[m**3+(j*len(S)+S.index(l))*m+a] if l in S else {}
     assert got==want;rst+=1
   for h in range(k+1):
    hit=set(range(h));surv=sum(hit<=set(S)for S in combinations(range(k),k//2))
    assert surv==(comb(k-h,k//2-h)if h<=k//2 else 0)
    assert surv*2**h<=comb(k,k//2);probchecks+=1
   # arbitrary actual monomials with repeats/collisions; exact quotient multiplication
   for _ in range(500):
    P=poly([(tuple((rng.randrange(3),rng.randrange(k),rng.randrange(m))for _ in range(rng.randrange(7))),rng.randrange(p))for _ in range(4)],p)
    Q=poly([(tuple((rng.randrange(3),rng.randrange(k),rng.randrange(m))for _ in range(rng.randrange(7))),rng.randrange(p))for _ in range(4)],p)
    assert normal(mul(P,Q,p),p)==mmul(normal(P,p),normal(Q,p),p)
    for m0 in P:
     M=match(m0)
     if M is not None:assert len(M)<=len({l for _,l,_ in m0})
    mulchecks+=1
 print('actual F3/F5/F7 residual matching normal forms',norm,'exact slot-zero restrictions',rst,'quotient products',mulchecks,'survival inequalities',probchecks)
if __name__=='__main__':main()
