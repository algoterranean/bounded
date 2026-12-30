from itertools import product
from math import prod,isqrt

def prime(n): # finite diagnostic only; theoretical verifier uses polynomial primality testing
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
def check_factor(n, rec):
    return (all(prime(p) and 1<=e<=n.bit_length() for p,e in rec)
            and all(rec[j][0]<rec[j+1][0] for j in range(len(rec)-1))
            and prod(p**e for p,e in rec)==n)
def factor(n):
    a=[]; p=2
    while p*p<=n:
        e=0
        while n%p==0:e+=1;n//=p
        if e:a.append((p,e))
        p+=1
    if n>1:a.append((n,1))
    return a
for n in range(1,1001):
    a=factor(n)
    assert check_factor(n,a)
    if a:
        assert not check_factor(n,a+[(a[-1][0],1)])
        assert not check_factor(n,a[:-1])
        assert not check_factor(n,[(a[0][0],a[0][1]+1)]+a[1:])
print('factor contracts',1000,'mutation rejects',2997)
# Nondeterministic contracts for bit-dependent query selection.
# Certificates c=0/1 are different but certify the same arithmetic value.
# Some virtual signs lead to empty next relation: coverage need not be total.
tested=0; partial=0; nonunique=0
for n in range(2,101):
    factors=factor(n); flag=len(factors)%2
    # keys=literal raw tags representing truth flags known in this finite toy.
    truth=(flag,1-flag,1)
    def transition(i,prefix):
        if i>0 and prefix[0]!=truth[0]: return []
        return [(i,truth[i],c) for c in (0,1) if check_factor(n,factors)]
    for v in product((0,1),repeat=3):
        paths=[([],[])]
        for i in range(3):
            nxt=[]
            for signs,cs in paths:
                for key,b,c in transition(i,signs):
                    if v[key]==b:nxt.append((signs+[b],cs+[c]))
            paths=nxt
        assert bool(paths)==(v==truth)
        if paths:assert len(paths)==8;nonunique+=len(paths)
        else:partial+=1
        tested+=1
print('latent policies',tested,'partial invalid paths',partial,'accepted certificate paths',nonunique)
# Integer-scaled versions of abstract coverage bound.
controls=0
for scale in (2,4,8,16):
    for actual,err,hybrid in product(range(8),repeat=3):
        if actual<=err:
            for uniform in range(actual+hybrid+1):
                for eligible in (0,scale*uniform):
                    assert eligible<=scale*(err+hybrid)
                    controls+=1
print('mass inequalities',controls)
