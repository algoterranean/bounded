"""Finite projected witness compatibility controls."""
from itertools import product
from random import Random
rng=Random(293)
checks=0
for _ in range(1200):
 # Two local parts, share fixed interface bit 2, remaining local bits unrestricted.
 # Left exclusive bits 0,1; right exclusive 3,4. Certify just 0 and 3.
 v=tuple(rng.randrange(2) for _ in range(5)); u=tuple(rng.randrange(2) for _ in range(5));u=u[:2]+(v[2],)+u[3:]
 # Local subformulas specify own certified bit and common interface.
 left=lambda a,w:a[0]==w[0] and a[2]==w[2]
 right=lambda a,w:a[3]==w[3] and a[2]==w[2]
 assert left(v,v) and right(v,v) and left(u,u) and right(u,u)
 c=(v[0],v[1],v[2],u[3],u[4]);assert left(c,v) and right(c,u)
 side=[rng.randrange(2) for _ in range(5)]
 hybrid=tuple(v[i] if side[i]==0 else u[i] for i in range(5))
 remote_conflict=(side[0]==1 and v[0]!=u[0]) or (side[3]==0 and v[3]!=u[3])
 assert remote_conflict == (not(left(hybrid,v) and right(hybrid,u)))
 checks+=1
print('PI-179 projected splice controls',checks)
