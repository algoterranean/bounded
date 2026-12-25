"""Finite component checks for PI-172."""
from random import Random
rng=Random(256)
for m in range(2,18,2):
 n=1<<m; mid=m//2
 t1=[int(x>>(m-mid)==0) for x in range(n)]
 t2=[int(x&((1<<mid)-1)==0) for x in range(n)]
 f=[int(x==0) for x in range(n)]
 v=[a-b for a,b in zip(t1,f)]
 assert sum(v)==(1<<mid)-1 and sum(t2)-1==(1<<mid)-1
 assert sum(a*b for a,b in zip(v,t2))==0
 assert [a*b for a,b in zip(t1,t2)]==f
for i in range(500):
 m=4; n=1<<m; f=[rng.randrange(2) for x in range(n)]
 ts=[[a+rng.randrange(4) for a in f] for j in range(3)]
 # Violation mass can overcount the same invalid extension.
 v=[ts[0][j]-f[j]+rng.randrange(4) for j in range(n)]
 W=sum(a*b*c for a,b,c in zip(v,ts[1],ts[2]))
 false=sum(ts[0][j]*ts[1][j]*ts[2][j] for j in range(n) if not f[j])
 assert false<=W
 assert all(ts[0][j]*ts[1][j]*ts[2][j]>=f[j] for j in range(n))
print('PI-172 cross-moment controls',508)
