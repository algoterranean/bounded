"""Finite exact exposure/moment controls and acyclic canonical padded service.
Toy bounded lengths only, not a probability proof or actual infinite oracle."""
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N

def invert(p,y,q,advice):
    n=len(p)
    x=(y+advice)%n
    for i in range(q):
        v=p[x]
        if v==y:return x
        x=(x+v+advice+1)%n # adaptive
    return x # final exposure in proof

tails=perms=checks=0
for n in (3,4,5,6):
    for q in (0,1,2):
        for aux in range(n):
            rates=[]
            for p in permutations(range(n)):
                s=sum(p[invert(p,y,q,aux)]==y for y in range(n))
                rates.append(Fraction(s,n));perms+=1
            for k in (1,2,3):
                mom=sum((s**k for s in rates),Fraction(0))/factorial(n)
                bound=Fraction(1)
                for j in range(1,k+1):bound*=min(Fraction(1),Fraction(j*(q+1),n))
                assert mom<=bound
                checks+=1
                for eps in (Fraction(1,3),Fraction(2,3),Fraction(1)):
                    tail=Fraction(sum(s>=eps for s in rates),factorial(n))
                    assert tail<=mom/(eps**k)
                    tails+=1
print('random permutation/advice finite cases',perms,'moment bounds',checks,'exact Markov tail tests',tails)

# Smaller physical fixture padding so every canonical request can actually
# be materialized. Generator subrequests use a strict-length acyclic rule.
def L(m):return 1<<(m+2)
def request(z):
    m=len(z);p=(1,)+(1,)*m+(0,)+tuple(z)
    return p+(0,)*(L(m)-len(p))
def decode(q):
    if not q or q[0]!=1:return None
    try: j=q.index(0,1)
    except ValueError:return None
    m=j-1
    if len(q)!=L(m) or len(q)<j+1+m:return None
    if any(q[j+1+m:]):return None
    return q[j+1:j+1+m]
table={};deps=checks=rejects=0
def answer(q):
    z=decode(q)
    if z is None:return 0
    return table[z]
for m in range(7):
    for z in product((0,1),repeat=m):
        v=0
        if m>=3:
            sub=request(z[:-3])
            assert len(sub)<=2**m and len(sub)<L(m)
            v=answer(sub);deps+=1
        # Actual one-variable raw unit from a compact finite descriptor.
        sign=(sum(z)+v)%2
        F=N.encode_formula([[(0,bool(sign))]])
        ws=[w for w in ((0,),(1,)) if N.raw_verify(F,w)]
        assert ws==[(sign,)]
        tag=z[-1] if z else 0
        table[z]=ws[0][0] if tag else int(bool(ws))
        q=request(z)
        assert decode(q)==z and answer(q)==table[z]
        other=q[:-1]+(1,)
        assert decode(other) is None and answer(other)==0
        rejects+=1;checks+=1
    assert len(table)==2**(m+1)-1
print('canonical padded service requests',checks,'shorter recursive edges',deps,
      'malformed padding rejected',rejects,'max actual padding length',L(6))
