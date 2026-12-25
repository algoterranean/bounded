"""Executable copies of G12, E13 and G14 plus discrete interpolation checks."""
from itertools import product
from math import ceil
count=0
for i,j,k in product(range(7),repeat=3):
    feasible=set()
    for xy,xz,yz in product(range(7),repeat=3):
        if xy+xz>i or xy+yz>j or xz+yz>k: continue
        for b in range(1+j+k-xy-xz-2*yz):
            feasible.add((xy+xz+yz,b))
    for t,b in product(range(7),repeat=2):
        d=max(0,t+b-j-k,(2*t+b-i-j-k)/2,t-i-j,t-i-k)
        paid=min(t+b-u-v for u,v in feasible if u<=t and v<=b)
        assert paid==ceil(d)
        count+=1
print(count)

from collections import Counter
from itertools import product
from math import sqrt
S = [tuple(map(int,s)) for s in
     '001 023 113 132 220 231 300 411 502 622 710'.split()]
P = {(x,y): 3 if x<3 else 4 for x,y,z in S}
Q = {(x,z): 3 if x<3 else 4 for x,y,z in S}
W = {(y,z): 9 if x<3 else 8 for x,y,z in S}
assert len(P)==len(Q)==len(W)==11
assert set(S)=={(x,y,z) for x,y,z in product(range(8),range(4),range(4))
                if (x,y) in P and (x,z) in Q and (y,z) in W}
C=Counter()
for (x,y),(v,z),(Y,Z) in product(P,Q,W):
    C[x!=v,(y!=Y)+(z!=Z)] += P[x,y]*Q[v,z]*W[Y,Z]
assert C[0,0]==1126
for i in range(2):
    for j in range(3):
        assert C[i,j]<=1126*7**i*3**j*(1+(j==1))
    print(*(C[i,j] for j in range(3)))
print((54+40*sqrt(2))**2/(16*1126))

from fractions import Fraction as R
from itertools import product
from math import sqrt
def audit(s,p,q,w):
    S=[tuple(map(int,row)) for row in s.split()]
    assert all(len({(u[i],u[j]) for u in S})==len(S)
               for i,j in [(0,1),(0,2),(1,2)])
    P={(x,y):v for (x,y,z),v in zip(S,p)}
    Q={(x,z):v for (x,y,z),v in zip(S,q)}
    W={(y,z):v for (x,y,z),v in zip(S,w)}
    C=[0]*6
    for x,y,v,z,Y,Z in product(range(8),range(4),range(8),range(4),range(4),range(4)):
        idx=3*(x!=v)+(y!=Y)+(z!=Z)
        C[idx]+=P.get((x,y),0)*Q.get((v,z),0)*W.get((Y,Z),0)
        if idx==0 and (x,y) in P and (v,z) in Q and (Y,Z) in W:
            assert (x,y,z) in S
    powers=[P[x,y]*Q[x,z]*W[y,z] for x,y,z in S]
    assert sum(powers)==C[0]
    print(C)
    return [R(x,C[0]*d) for x,d in zip(C,[1,6,9,7,42,63])],powers
s='001 023 113 132 220 231 300 411 502 622 710'
r,u=audit(s,[3]*6+[4]*5,[3]*6+[4]*5,[9]*6+[8]*5)
assert max(r)==1
print(sum(map(sqrt,u))**2/(16*sum(u)))
s='001 012 100 123 210 231 313 421 522 632 733'
sq=lambda a:[x*x for x in a]
r,u=audit(s,sq([49,44,49,44,46,44,55,54,55,55,55]),
          sq([46,44,49,44,49,44,54,55,55,55,55]),
          sq([53,47,57,46,53,47,50,50,49,49,49]))
s='001 010 112 121 223 232 330 303 402 520 613 731'
t,v=audit(s,[2]*8+[3]*4,[2]*8+[3]*4,[144]*8+[169]*4)
def fidelity(w):
    a=[int(sqrt(x)) for x in w]
    assert sq(a)==w
    return R(sum(a)**2,16*sum(w))
z=R(109,250)
mix=[(1-z)*x+z*y for x,y in zip(r,t)]
assert max(mix)==1
print([float(x) for x in mix])
f=(1-z)*fidelity(u)+z*fidelity(v)
print(f,float(f))
assert f>R(6825,10000)
assert f==R(837439977499033,1227006147213000)
assert R(128+11*12,23*16)==R(65,92)>f
cases=0
for k in range(1,6):
    for v in product(range(5), repeat=6):
        gap=sum(x*x for x in v)**3+k*(k+1)*sum(x**6 for x in v)-(2*k+1)*sum(x**3 for x in v)**2
        nz=[x for x in v if x]
        assert gap>=0
        assert (gap==0)==(not nz or (len(set(nz))==1 and len(nz) in (k,k+1)))
        cases+=1
print("Integer interpolation cases",cases)
