from random import Random
r=Random(1694)
def cap(L,N,d):
    if d<=0:return False
    if L==0 or d>=L.bit_length():return True
    x=1
    for _ in range(d):x=min(L,x*(N+2))
    return x==L
c=0
for _ in range(10000):
    L=r.randrange(1<<r.randrange(1,80));N=r.randrange(1000);d=r.randrange(1,100)
    assert cap(L,N,d)==(L<=(N+2)**d);c+=1
# Finite representative analogues: each fixed polynomial-word bound eventually dominated
a=0
for n in range(4,260):
    q=1<<(n.bit_length()**2)
    if q.bit_length()>n:continue
    for k in range(1,n.bit_length()+1):
        assert n**k<=q
        for L in (0,n**k,n**k//2):
            assert cap(L,0,n) and cap(L,17,n);a+=1
print('exact capped comparison controls',c,'common-degree finite controls',a)
