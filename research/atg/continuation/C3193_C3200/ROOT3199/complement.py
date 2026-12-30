"""Field-valued PCR / sparse NS with actual complement y=1-x.
Exact pair-cancellation restrictions and matching-normal quotient controls."""
from itertools import product,combinations
from collections import defaultdict
from fractions import Fraction
from math import comb
from random import Random
# variable tuple (lane,mode,slot,row), lane0=x, lane1=1-x
def poly(terms,p):
 R={}
 for m,c in terms:
  m=tuple(sorted(m));R[m]=(R.get(m,0)+c)%p
 return {m:c for m,c in R.items()if c}
def mul(P,Q,p):return poly([(a+b,c*d)for a,c in P.items()for b,d in Q.items()],p)
def rank_eqs(m,k,p):
 for a,b,c in product(range(m),repeat=3):
  yield poly([(((0,0,l,a),(0,1,l,b),(0,2,l,c)),1)for l in range(k)]+[((),-int(a==b==c))],p)
def field_shift(m,k,p):
 for j,l,a in product(range(3),range(k),range(m)):
  x=(0,j,l,a);y=(1,j,l,a)
  yield poly([((x,)*p,1),((x,),-1)],p)
  yield poly([((y,)*p,1),((y,),-1)],p)
  yield poly([((x,),1),((y,),1),((),-1)],p)
def restrict(P,k,chosen,cs,p):
 # pairs (2i,2i+1); every lane receives c or −c, y receives 1−that.
 drop={2*i+e:(c if e==0 else -c)%p for i,c in zip(chosen,cs)for e in (0,1)}
 keep={v:i for i,v in enumerate(v for v in range(k)if v not in drop)}
 out=[]
 for m,c in P.items():
  M=[]
  for lane,j,l,a in m:
   if l in drop:c=c*(drop[l] if lane==0 else 1-drop[l])%p
   else:M.append((lane,j,keep[l],a))
  if c:out.append((tuple(M),c))
 return poly(out,p)
def matching(m):
 pairs=set(m)
 if len({x for x,y in pairs})!=len(pairs)or len({y for x,y in pairs})!=len(pairs):return None
 return tuple(sorted(pairs))
def mmul(P,Q,p):
 out=[]
 for a,c in P.items():
  for b,d in Q.items():
   z=matching(a+b)
   if z is not None:out.append((z,c*d))
 return poly(out,p)
def normal(P,p):
 out=[]
 for m,c in P.items():
  R={():c}
  for lane,j,l,a in m:
   X={((a,l),):1}if lane==0 else {():1,((a,l),):p-1}
   R=mmul(R,X,p)
  out+=list(R.items())
 return poly(out,p)
def survival_upper(m,p,q):
 t=len({v[2]//2 for v in m});s=len({v[2] for v in m})
 assert 2*t>=s
 # choose independent pair status with prob 1/2, then conditional on central count
 cnt=0
 for status in product(range(4),repeat=q):
  # status 0,1,2 assigned c=0,1,-1 each mass1/6, status3 keep mass1/2
  chosen=tuple(i for i,v in enumerate(status)if v<3)
  if len(chosen)!=q//2:continue
  cs=[(0,1,p-1)[status[i]]for i in chosen]
  if restrict({m:1},2*q,chosen,cs,p):cnt+=1
 den=comb(q,q//2)*3**(q//2)
 assert Fraction(cnt,den)<=min(Fraction(1),Fraction(q+1)*Fraction(5,6)**t)
 return cnt,den
def main():
 rng=Random(3199);rr=fr=norm=probs=mc=0
 for p in (2,3,5,7,11):
  for m,q in ((3,2),(4,3),(5,4)):
   k=2*q;P=list(rank_eqs(m,k,p));F=list(field_shift(m,k,p))
   for i,E in enumerate(P):
    a,b,c=i//m**2,(i//m)%m,i%m
    want=poly([((),-1)]+[(((a,l),),1)for l in range(k)],p)if a==b==c else {}
    assert normal(E,p)==want;norm+=1
   for E in F:assert not normal(E,p);norm+=1
   for S in combinations(range(q),q//2):
    for cs in product((0,1,p-1),repeat=len(S)):
     newk=k-2*len(S)
     expected=list(rank_eqs(m,newk,p));assert [restrict(E,k,S,cs,p)for E in P]==expected;rr+=len(P)
     keep={l:i for i,l in enumerate(l for l in range(k)if l//2 not in S)}
     newF=list(field_shift(m,newk,p))
     for j,l,a in product(range(3),range(k),range(m)):
      i=((j*k+l)*m+a)*3
      for h in range(3):
       want=newF[((j*newk+keep[l])*m+a)*3+h]if l in keep else {}
       assert restrict(F[i+h],k,S,cs,p)==want;fr+=1
   for _ in range(30):
    M=tuple(sorted((rng.randrange(2),rng.randrange(3),rng.randrange(k),rng.randrange(m))for _ in range(rng.randrange(2*k+1))))
    survival_upper(M,p,q);probs+=1
    N=tuple(sorted((rng.randrange(2),rng.randrange(3),rng.randrange(k),rng.randrange(m))for _ in range(6)))
    assert normal(mul({M:1},{N:1},p),p)==mmul(normal({M:1},p),normal({N:1},p),p)
    assert all(len(z)<=len({v[2]for v in M})for z in normal({M:1},p))
    mc+=1
 print('actual F2/F3/F5/F7/F11 rank residual pair restrictions',rr,'field/complement rows',fr,'matching normal forms',norm,'conditional survival exact counts',probs,'quotient products',mc)
if __name__=='__main__':main()
