"""Uniform p-digit, paid unary p/k sparse NS verifier; optional complement lane.
Coefficient monomials use physically repeated variable indices."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'G3196'))
import primefield3196 as F
from complement import poly
def gamma(n):return bytes(F.gamma(n))
def pack(p,terms,comp=False):
 out=gamma(p)+bytes([int(comp)])+gamma(len(terms))
 for a,m,c in terms:out+=gamma(a)+gamma(c)+gamma(len(m))+b''.join(gamma(x)for x in m)
 return out+b'\1'
def parse(s,p,n,k,comp):
 if not s or s[-1]!=1 or any(x not in (0,1)for x in s):return None
 i=0;end=len(s)-1
 def read():
  nonlocal i
  z=0
  while i<end and s[i]==0:z+=1;i+=1
  if i+z>=end:raise ValueError
  a=0
  for b in s[i:i+z+1]:a=2*a+b
  i+=z+1;return a-1
 try:
  if read()!=p or i>=end or s[i]!=int(comp):return None
  i+=1;L=[];prev=None;t=read();nv=3*n*k
  if t>end-i:return None
  for _ in range(t):
   a,c,l=read(),read(),read()
   if a>=n**3+nv*(3 if comp else 1)or not 1<=c<p or l>end-i:return None
   m=[]
   for j in range(l):
    x=read()
    if x>=nv*(2 if comp else 1)or(m and x<m[-1]):return None
    m.append(x)
   key=(a,tuple(m))
   if prev is not None and key<=prev:return None
   prev=key;L.append((a,tuple(m),c))
  return L if i==end else None
 except (ValueError,IndexError):return None
def axiom(T,n,k,p,a,comp):
 nv=3*n*k
 if a<n**3:
  i,j,h=a//(n*n),(a//n)%n,a%n
  return [((l*3*n+i,l*3*n+n+j,l*3*n+2*n+h),-1)for l in range(k)]+[((),T[a])]
 v=a-n**3
 if v<nv*(2 if comp else 1):return [((v,)*p,1),((v,),-1)]
 v-=2*nv;assert comp and v<nv
 return [((v,),1),((nv+v,),1),((),-1)]
def check(Twire,n,Pwire,Kwire,s,comp=False):
 ob=F.instance_paid(Twire,n,Pwire,Kwire)
 if ob is None:return False
 T,p,k=ob;L=parse(s,p,n,k,comp)
 if L is None:return False
 return poly([(m+v,c*d)for a,m,c in L for v,d in axiom(T,n,k,p,a,comp)],p)=={():1}
def d2(p):
 # scalar D2 core embedded in side n=p (paid p<=n), rank budget1; remaining coordinates zero.
 n=p;k=1;T=tuple(int(i==j==h and i<2)for i,j,h in product(range(n),repeat=3))
 I=lambda i,j,h:(i*n+j)*n+h;L=[]
 for h in range(2):
  L.append((I(1,1,h),(),p-1))
  for j in range(2):
   L.append((I(0,0,h),(1,n+1,2*n+j),p-1));L.append((I(0,1,h),(1,n,2*n+j),1))
 L=[(a,m,p-c)for a,m,c in L];L.sort();return T,n,k,L
def main():
 for p in (2,3,5,7):
  T,n,k,L=d2(p);nv=3*n*k
  wire=F.encode_digits(T,p)+b'\1';P=b'\1'*(p+1);K=b'\1'*(k+1)
  s=pack(p,L);assert check(wire,n,P,K,s)
  # multiply the entire valid identity by x_0+y_0, subtract shift relation.
  terms=[(a,tuple(sorted(m+(v,))),c)for a,m,c in L for v in (0,nv)]
  terms.append((n**3+2*nv,(),p-1))
  terms.sort();s2=pack(p,terms,True)
  assert check(wire,n,P,K,s2,True)and not check(wire,n,P,K,s2,False)
  assert not check(wire,n,P,K,s2[:-1],True)
  assert not check(wire,n,P,K,pack(p,terms[:-1],True),True)
  assert not check(wire,n,P[:-1],K,s,False)
  assert not check(wire,n,P,K,pack(p+2,L),False)
  print('uniform paid sparse',p,n,'ordinary bits',len(s),'complement NS bits',len(s2),'actual 21 coefficient monomials, malformed rejects PASS')
if __name__=='__main__':main()
