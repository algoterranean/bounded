"""Actual one-step native YES records and exact raw tag/class controls.
Finite toy f is not assumed one-way. Cryptographic reductions are external.
"""
from pathlib import Path
from itertools import product
import sys
sys.dont_write_bytecode=True
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C1201'))
from native_wrapper1130 import Row,Machine,serialize,parse,scan_index

def raw(f):
    b=[]
    for c in f:
        b += [0,0,0]
        for j,p in c:b += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        b += [0,0,1]
    return tuple(b+[1])
def parse_raw(w):
    i=0;out=[]
    while w[i:]!=(1,):
        assert w[i:i+3]==(0,0,0);i+=3;c=[]
        while w[i:i+3]!=(0,0,1):
            assert w[i:i+2]==(0,1);p=not w[i+2];i+=3;j=0
            while w[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and w[i:i+3]==(1,0,1);i+=3;c.append((j-1,p))
        i+=3;out.append(tuple(c))
    return out

def verify(F,a):
    f=parse_raw(F);n=max((j+1 for c in f for j,p in c),default=0)
    return bool(a) and a[-1]==1 and len(a)==n+1 and all(any(bool(a[j])==p for j,p in c) for c in f)
P=((0,True),(0,False));Q=tuple(reversed(P));B=[((0,True),),((0,False),)]
def tagged(y):return raw([P]*len(y)+[Q]+[P if b==0 else Q for b in y]+B)
def kappa(F):
    f=parse_raw(F);n=0
    while n<len(f) and f[n]==P:n+=1
    if n<len(f) and f[n]==Q and len(f)==2*n+1+len(B) and all(c in (P,Q) for c in f[n+1:2*n+1]) and f[2*n+1:]==B:return raw(B)
    return F

def e_yes(payload=()):
    q=1+len(payload)
    def rule(i,a,w):
        if i==0:return Row(q,(0,)*5+(1,)*6)
        return Row(i,(payload[i-1],0,0,0,0,1,1,1,1,1,1))
    rows=tuple(rule(i,a,w) for i in range(q) for a in range(4) for w in product(range(3),repeat=5))
    code=serialize(rows,q,5);assert parse(code,5)==(q,rows)
    return code,q,rows

def actual_yes(F,e):
    code,q,rows=e;m=Machine(F,5,q,lambda s,a,w:rows[scan_index(s,a,w)])
    assert m.run(2)==q and m.t==1
    return True

def toy(x):return tuple(int(b)^1 for b in x)
plain=e_yes();raw_checks=0;native_checks=0;payload_checks=0
for n in range(1,9):
    A=raw([((i,True),(i,False)) for i in range(n)])
    assert actual_yes(A,plain);native_checks+=1
    assert verify(A,(0,)*n+(1,))
    canonical=tagged(toy((0,)*n));assert kappa(canonical)==raw(B)
    tags=set()
    for x in product((0,1),repeat=n):
        y=toy(x);F=tagged(y)
        assert F not in tags;tags.add(F)
        assert verify(A,x+(1,)) and kappa(F)==kappa(canonical)
        assert not verify(F,(0,1)) and not verify(F,(1,1));raw_checks+=1
        assert actual_yes(F,plain);native_checks+=1
        if n<=4:
            data=tuple(y);e=e_yes(data);q=e[1];rows=e[2]
            assert tuple(rows[scan_index(i,0,(0,)*5)].actions[0] for i in range(1,q))==data
            assert actual_yes(A,e) and actual_yes(raw(B),e);payload_checks+=2
print(f'exact raw free-witness/tag/class controls={raw_checks}; actual native one-step YES controls={native_checks}; unreachable payload physical controls={payload_checks}')
