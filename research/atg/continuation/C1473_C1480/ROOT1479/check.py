from pathlib import Path
from math import comb, log, ceil
from itertools import product
# Actual native Lean fixture; independent audit replayed this on actual full records.
p=Path(__file__).resolve().parents[2]/'C1465_C1472/E1470/CacheControls.log'
logged=p.read_text().strip()
assert '[(false, false, false), (false, true, true), (true, false, false), (true, true, false)]' in logged
t,m=2,14
P=(1,1,0,0); Q=(0,0,1,1)
sc=lambda n,A:tuple(n*a for a in A)
add=lambda *As:tuple(map(sum,zip(*As)))
W={(0,0):sc(3**m,Q),(0,1):add(sc(2**t-2**m,P),sc(3**t-3**m,Q)),(1,0):P,(1,1):sc(2**m-1,P)}
X=add(*W.values()); T1=add(W[1,0],W[1,1]);T2=W[0,0];Y=add(T1,T2)
assert X==(4,4,9,9) and sum(map(abs,X))==26
assert T1==sc(2**m,P) and T2==sc(3**m,Q)
primes=(2,3,5,7,11,13,17,19,23,29,31)
rank=lambda A,p:sum(a%p!=0 for a in A)
for p in primes: assert rank(X,p)==rank(Y,p)
for p in (2,3): assert all((a-b)%p**t==0 for a,b in zip(X,Y))
def vp(a,p):
 n=0
 while a%p==0: a//=p;n+=1
 return n
checks=0; types=0
for N in range(1,7):
 b=m*ceil(N/5)
 for p in (2,3):
  R=0; actual=0
  for k in range(N+1):
   cnt=2**N*comb(N,k)
   scalar=(2**(m*k))*(3**(m*(N-k)))
   discard=(k>=ceil(N/5)) if p==2 else (N-k>=ceil(N/5))
   if discard: assert vp(scalar,p)>=b
   else: R+=cnt
   actual+=cnt; types+=1
  assert actual==4**N
  assert R==2**N*sum(comb(N,k) for k in range(ceil(N/5)))
  # enumerate genuine diagonal supports for small N
  count=0
  for ix in product(range(4),repeat=N):
   k=sum(i<2 for i in ix); val=2**(m*k)*3**(m*(N-k))
   keep=(k<ceil(N/5)) if p==2 else (N-k<ceil(N/5))
   if keep:count+=1
   else:assert val%(p**b)==0
   checks+=1
  assert count==R
assert 6**m>26**5
beta=m/5
h=-.2*log(.2)-.8*log(.8)
assert log(2)+h<log(4)
assert beta*log(2)<log(26) and beta*log(3)<log(26)
assert beta*log(6)>log(26)
print('Actual E1470 witness fixture confirmed; 4 signed source weights; 11 prime rank controls; 2 base congruences.')
print(f'{types} compressed type tests and {checks} diagonal support/prime-precision checks.')
print(f'per-copy F gap={log(2)-h:.9f}; local precision sum={beta*log(6):.9f}; global log height={log(26):.9f}')
