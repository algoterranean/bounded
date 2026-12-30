"""Literal field-valued sparse NS certificate: paid repeated index words.
Axioms rank residuals in lex coordinate order then x^p−x. No complement lane."""
from sparse import poly
from itertools import product
def gamma(x):
 s=bin(x+1)[2:];return '0'*(len(s)-1)+s
def read(s,i):
 j=i
 while i<len(s)and s[i]=='0':i+=1
 if i==len(s):raise ValueError
 q=i-j
 if i+q>=len(s):raise ValueError
 return int(s[i:i+q+1],2)-1,i+q+1
def pack(terms):
 # lex ordered (axiom, sorted repeated indices), nonzero coefficients
 z=gamma(len(terms))
 for a,m,c in terms:z+=gamma(a)+gamma(c)+gamma(len(m))+''.join(gamma(x)for x in m)
 return z+'1'
def parse(s,p,n,k):
 if any(x not in '01'for x in s)or not s or s[-1]!='1':return None
 try:
  t,i=read(s,0);L=[];prev=None;nv=3*n*k
  if t>len(s):return None
  for _ in range(t):
   a,i=read(s,i);c,i=read(s,i);l,i=read(s,i)
   if a>=n**3+nv or not 1<=c<p or l>len(s)-i:return None
   m=[]
   for j in range(l):
    v,i=read(s,i)
    if v>=nv or (m and v<m[-1]):return None
    m.append(v)
   key=(a,tuple(m))
   if prev is not None and key<=prev:return None
   prev=key;L.append((a,tuple(m),c))
  return L if i==len(s)-1 else None
 except (ValueError,IndexError):return None
def axiom(T,n,k,p,a):
 nv=3*n*k
 if a<n**3:
  i,j,h=a//(n*n),(a//n)%n,a%n
  return [((l*3*n+i,l*3*n+n+j,l*3*n+2*n+h),1)for l in range(k)]+[((),-T[a])]
 v=a-n**3;assert v<nv
 return [((v,)*p,1),((v,),-1)]
def check(T,n,k,p,s):
 if len(T)!=n**3 or any(not 0<=x<p for x in T):return False
 L=parse(s,p,n,k)
 if L is None:return False
 return poly([(m+v,c*d)for a,m,c in L for v,d in axiom(T,n,k,p,a)],p)=={():1}
def diagonal2(p):
 n=2;k=1;T=tuple(int(i==j==h)for i,j,h in product(range(n),repeat=3))
 # contraction of third mode (1,1): Pij = sum of two residuals.
 # 1 = -u1v1(w0+w1) P00 - P11 + u1v0(w0+w1) P01.
 L=[]
 for h in range(2):
  L.append((6+h,(),p-1))
  for j in range(2):
   L.append((h,(1,3,4+j),p-1));L.append((2+h,(1,2,4+j),1))
 L.sort();s=pack(L);assert check(T,n,k,p,s)
 assert not check(T,n,k,p,s[:-1]);assert not check(T,n,k,p,pack(L[:-1]))
 return len(s),len(L)
def main():
 for p in (3,5,7):
  bits,terms=diagonal2(p);print('actual Fp sparse NS paid certificate D2 budget1',p,bits,'coefficient monomials',terms)
  s=pack([(0,(),p-1)]);assert check((1,),1,0,p,s)
  assert not check((0,),1,0,p,s)
if __name__=='__main__':main()
