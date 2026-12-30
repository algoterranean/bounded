from ns3148 import *
from itertools import product
# Exact original rank3/F2 versus rank2/GF4 tensor and field witness (ROOT3143).
d=(2,2,2);k=2;T=(1,0,0,1,0,1,1,1);n,eq=eqpoly(T,d,k);N=len(T)
w=(1,2,3,1,1,2,1,3,2,1,1,3)
def mul4(a,b):
    o=0
    while b:
        if b&1:o^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return o
def ev(P,x,mul):
    o=0
    for m in P:
        v=1
        for i in m:v=mul(v,x[i])
        o^=v
    return o
assert all(ev(p,w,mul4)==0 for p in eq[:N])
assert any(ev(p,w,mul4)!=0 for p in eq[N:])
typ,q=partition(T,d,k);assert typ=='no' and verify_paid(T,d,b'\1\1\1',q)
coef=decode(q,n,N+n);assert encode(coef,n)==q
P=pc_expand(T,d,k,q);assert pc_check(T,d,k,P)
# Guard all source polynomial and candidate lanes, never a Boolean PIT.
thousands=sum(len(m)+1 for _,_,p in P for m in p)
nrows=sum(map(len,coef));expunits=sum(len(m) for p in coef for m in p)
def check_identity(coeff,x,mul):
    o=0
    for a,b in zip(coeff,eq):o^=mul(ev(a,x,mul),ev(b,x,mul))
    return o
assert check_identity(coef,w,mul4)==1
assert any(len(set(m))<len(m) for p in coef for m in p)
# Same Boolean-point function, different formal polynomial: add a Boolean
# equation to a coordinate coefficient (nonzero product in polynomial ring).
bad=[set(p) for p in coef];bad[0]^={(0,0),(0,)}
fake=encode(bad,n);assert not verify(T,d,k,fake)
for x in product((0,1),repeat=n):
    assert check_identity(bad,x,lambda a,b:a&b)==1
# Remove all Boolean coefficients: true extension common zero now excludes.
bad2=encode(list(coef[:N])+[()]*n,n);assert not verify(T,d,k,bad2)
assert check_identity(list(coef[:N])+[()]*n,w,mul4)==0
# Cheap malformed and tampered packet cases, wrong paid marker or shape.
rejects=0
for badq in (q[:-1],q+b'\1',q+b'\0',bytes([2])+q[1:],bytes([0])*100+q,
             encode([()]*(N+n),n),fake,bad2):
    assert not verify(T,d,k,badq);rejects+=1
for K in (b'',b'\1\0\1',b'\1',b'\1\1'):
    assert not verify_paid(T,d,K,q);rejects+=1
assert not verify(T,(10**100,2,2),k,q);rejects+=1
assert not verify(T[:-1],d,k,q);rejects+=1
# Repeated monomial, noncanonical order and invalid variable marker tests.
# Hand-wire packet since encoder deliberately rejects noncanonical rows.
def wire(rows):
    out=list(gamma(1))+list(gamma(len(rows)))
    for m in rows:
        out+=gamma(len(m))
        for j in m:out+=gamma(j)
    return bytes(out+[1])
for rows in (((0,),(0,)),((1,),(0,)),((1,0),),((n,),)):
    assert decode(wire(rows),n,1) is None;rejects+=1
# Checker catches an actual incorrect proof line.
badpc=P[:];op,ar,p=badpc[-1];badpc[-1]=(op,ar,())
assert not pc_check(T,d,k,badpc)
# Rank0 negative scalar/positive zero and actual rank1 positive.
for A,shape,L,kind in (([1],(1,1,1),0,'no'),([0],(1,1,1),0,'yes'),([1],(1,1,1),1,'yes')):
    a,v=partition(A,shape,L);assert a==kind
    if a=='no':assert verify_paid(A,shape,b'\1',v) and pc_check(A,shape,L,pc_expand(A,shape,L,v))
print('actual sparse NS rank3/F2 rank2/GF4 tensor',len(q),'packet bits',nrows,'coefficient monomials',expunits,'paid exponent units',
      'explicit PC lines',len(P),'PC monomial variable units',thousands)
print('actual GF4 common zero Boolean lane essential; Boolean-only forged identity',2**n,'Boolean checks rejected formally; malformed/repeat/range rejects',rejects,'PC mutant reject 1','rank-zero/positive branches 3')
